import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4586)) (leaf 0x1822844f821)) (.fork (leaf 0x19e1bc2f84f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35462855)) (.fork (leaf 0xda1ac3282d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0xfa1742a81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021f43d875) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e62dc598a3)) (.fork (leaf 0xee1642b847) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3446784f)) (.fork (leaf 0xea1b432845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x153876)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xe616c2a853) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x108a0f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0xce19431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15623445883) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0xf21a433865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 51 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1706d929e)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xe214427849) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043c841) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1a433847) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x188f0a2ac)) (leaf 0x1e22c456891)) (.fork (leaf 0x1aa15429815) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61dc39833) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3446684d)) (.fork (leaf 0x1ca1b432863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61b43584b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10314b) (leaf 0x87)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e8ec)) (leaf 0x16a2b4528a3)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1942682d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea2f45a835)) (.fork (leaf 0xee15c29817) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x116a2b)) (.fork (leaf 0xea1cc2a835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de37c6784f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15587a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xe615c29843) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c428831) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a232462889)) (.fork (leaf 0xd619c31843) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2344580d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xf61742d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e43a869) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2844f88f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x176ee62a2)) (leaf 0x1d22e454889)) (.fork (leaf 0x2a0340380600a213826010) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x10e1c5)) (.fork (leaf 0x1021842e859) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215c2a819) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b7)) (leaf 0x1762d459893)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1a432825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1742d855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 56 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca592)) (leaf 0x1c62ac51883)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43282d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023045f8b1)) (.fork (leaf 0xc217c2d857) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1642b817) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d439855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ca1d432825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2644a893) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x154878)) (leaf 0x17a2b44682d)) (.fork (leaf 0xb615c29843) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c437831) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1111c7)) (.fork (leaf 0xd619431823) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1101ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822e45a899)) (.fork (leaf 0xf21642a849) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea39462865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 52 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1736df2a0)) (leaf 0x1d22a453889)) (.fork (leaf 0xe214427811) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc39837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66891)) (.fork (leaf 0xde19c31847) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x110197) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18c7112ae)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca19431845) (leaf 0x12589a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e638c69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e636c69893)) (.fork (leaf 0xf61ac3184b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14f86e)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xe21442784d) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21bc35867) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043f871) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae15c23817) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d432855) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x185703604)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61d439863) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba344668c5)) (.fork (leaf 0x1c61cc33863) (leaf 0x124818))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x10f18d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c460881)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x152874)) (leaf 0x1762b45588b)) (.fork (leaf 0xe615c2a853) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19226444809) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21842c857) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c2344668c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17627c4d893) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bf)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe1642b847) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ca1d434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16224446889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239454869)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba35462895)) (.fork (leaf 0xe21b435865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4c821) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1686c929a)) (leaf 0x1c629c51883)) (.fork (leaf 0x19e1bc2780f) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x118a2f)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021f43d85d) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1ae1642b847) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be33c6388f)) (.fork (leaf 0xda19422825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17def42a6)) (leaf 0x1da2c4568ab)) (.fork (leaf 0xe615429843) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c437869) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x15623c45883) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21642a849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466851)) (.fork (leaf 0xd219c32829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 52 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 58 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1508f0)) (leaf 0x1622a453889)) (.fork (leaf 0xc214427811) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x20220438841) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1a433827) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1578fe)) (leaf 0x1e22c456831)) (.fork (leaf 0x1aa1742c855) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1d432863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc69873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61bc35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x4f01e)) (.fork (leaf 0x1be27c4781f) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16c6d129c)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xa213c26849) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c631461883)) (.fork (leaf 0xfe17c2d857) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae15c29817) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d432835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x184f022aa)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xe616c29843) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61dc3a873) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b234464889)) (.fork (leaf 0xe619c31843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023c4748d1)) (.fork (leaf 0x19a2b44680d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de39c71867)) (.fork (leaf 0x1021e42c839) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635469893)) (.fork (leaf 0xf21a432849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc60881)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 60 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1776e72a2)) (leaf 0x1762b4558a3)) (.fork (leaf 0xb615c2a853) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642b849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234467891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2bb)) (leaf 0x1762d459833)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de344678c7)) (.fork (leaf 0xea1a432845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a224447889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1822fc5b89f)) (.fork (leaf 0xba16c2681d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235462895)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 56 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb594)) (leaf 0x15a2a4528a3)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x19222424809))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43284d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023045e8a1)) (.fork (leaf 0xc217c2d81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1101df)) (.fork (leaf 0xea1cc32835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19e31c4784f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1816fb2a8)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xb615c29813) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19231c62889)) (.fork (leaf 0xe619431823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4778ed)) (.fork (leaf 0x19a2444688b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021e43b859) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x10f19b) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 59 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x151872)) (leaf 0x1722a452889)) (.fork (leaf 0x1a214427811) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f859) (leaf 0x121892))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b3)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1b434865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11718f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0xc21742d81d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba35469855)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16f6d729e)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1a21442784d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043e871) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd219c31827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1568fc)) (leaf 0x1822c456891)) (.fork (leaf 0xba15429845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da374688cd)) (.fork (leaf 0xea1b432863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x19e2444788b) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf616c2984b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c638a7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43584b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x85)) (.fork (leaf 0x13e25c4781f) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a6ed2a4)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1a615c2a853) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x11e23445883) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642b849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1762dc59893)) (.fork (leaf 0xbe1642b817) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3446784f)) (.fork (leaf 0x1ca1a432845) (leaf 0x12681c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a228448889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1742a84d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x10817b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 57 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14d86a)) (leaf 0x1c22844f821)) (.fork (leaf 0x19e17c2780f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x10d1bf)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021f43d86d) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e62dc59893)) (.fork (leaf 0xb215c23817) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439865) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de37c678c7)) (.fork (leaf 0x1ca1d436865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16626c49883) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1538f6)) (leaf 0x1622b45588d)) (.fork (leaf 0xb615429813) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021c43786d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c619c32863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x13623c45883) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642b819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da39471865)) (.fork (leaf 0xee19c2b837) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0xd219c32849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17627c4d81b) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x150870)) (leaf 0x15229c52889)) (.fork (leaf 0x1a214427849) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc2782f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x19a31461845)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x20220438861) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1a433827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15787e)) (leaf 0x1622b448831)) (.fork (leaf 0xba1642a845) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da374668c5)) (.fork (leaf 0xea19431825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e27c4780f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf616c2581b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x4e01c)) (.fork (leaf 0x17e27c4781f) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16bed029c)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a631461883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea2d452835)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1181df)) (.fork (leaf 0xf21d432855) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be33c4784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1558fa)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xe615c29813) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b61742d84b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e434839) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21a432829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee65ca)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x104151) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x10f1c5)) (.fork (leaf 0x1021842c851) (leaf 0xce595242))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3345686d)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21642b855) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467891)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b9)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be344678c7)) (.fork (leaf 0x1ca1b434865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224447889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xba16c2a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 56 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(bitC h 39 0 1 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1696cb29a)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15222414809))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b42682d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023045e8b9)) (.fork (leaf 0xc217c2d84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xbe15c29847) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca19422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1548f8)) (leaf 0x1da2b44682d)) (.fork (leaf 0xe616c2b853) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1151c7)) (.fork (leaf 0xe619431843) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1161ef)) (.fork (leaf 0x15a2444688b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf21642a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43b869) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 52 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x173ee02a0)) (leaf 0x1622a452889)) (.fork (leaf 0x1a21c42884f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23646b899)) (.fork (leaf 0x1de1bc35867) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ca354668c5)) (.fork (leaf 0x10aa13) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23b4668ad)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce19c31847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722644b889) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18ff1862e)) (leaf 0x16e2d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61ec39853) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca19431825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c69853)) (.fork (leaf 0x1d61ec35863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f8ee)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xa213c26811) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2022043e879) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1d432835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15687c)) (leaf 0x1622b454831)) (.fork (leaf 0x109153) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da344668c5)) (.fork (leaf 0xe61ac31843) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2444788b) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b435863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(bitC h 40 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1528f4)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xae15429813) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1922a444809) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e2344668c9)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x129822))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e4748d9)) (.fork (leaf 0x1b627c4d893) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x63e)) (leaf 0x1762dc598a3)) (.fork (leaf 0xee17c2c857) (leaf 0x20238440861))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446788f)) (.fork (leaf 0xd219422825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc21742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x104a07) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21b43582d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(finish h)⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x168eca29a)) (leaf 0x1662ac51883)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12222408809))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43284d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045f8bd)) (.fork (leaf 0x10915d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d638c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e62ec59893)) (.fork (leaf 0xee1642b817) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1b432845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e6f52a6)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xe615429813) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10d1ef)) (.fork (leaf 0x15626c45883) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21642a819) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233448851)) (.fork (leaf 0x1d21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 58 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x172ede2a0)) (leaf 0x1722a453889)) (.fork (leaf 0x1a21842884f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3384f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1bc33863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18bf102ae)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215422815) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xca18c22825) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e638c698b3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5602c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16ced229c)) (leaf 0x16a2b4548a5)) (.fork (leaf 0xc21442784d) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee37c6b857)) (.fork (leaf 0x10a16d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2022043f879) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21d42a835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1857032aa)) (leaf 0x1822c4568a9)) (.fork (leaf 0xe616c29813) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b617c2d853) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ce38c63867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635469853)) (.fork (leaf 0xf21a432829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f460881)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e75cc)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xae15429843) (leaf 0xda19416825))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b23544c859)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce324638c3)) (.fork (leaf 0x10218428821) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c48851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x112a23)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bd)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xb215c29817) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1a432825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14224446889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239464869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 56 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14e86c)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc217c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea2e45a835)) (.fork (leaf 0xae14c23817) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1121df)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de37c6788f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a25449815) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x181efc2a8)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1a616c2b853) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c434831) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac33863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b61742d853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4d897) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 59 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1518f2)) (leaf 0x1722c454889)) (.fork (leaf 0xc214426849) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3582f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1021842f851) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc39867) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2b5)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1a432845) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x12223c46889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x10e1bd)) (.fork (leaf 0xba16c2a84d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(start h 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16fed829e)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xc214427849) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3384f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043c871) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1942a835) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1bc34867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1887092ac)) (leaf 0x1822c456831)) (.fork (leaf 0x1aa1742a853) (leaf 0x20230440841))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba3446688d)) (.fork (leaf 0xda19431845) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17aeee2a4)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xb615429843) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6985b)) (.fork (leaf 0x10716f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae33c638c3)) (.fork (leaf 0xce19431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642b819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466891)) (.fork (leaf 0xe21a433865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0x1ca1a432825) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a22c448889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xba1542681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x10a17b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0xda1ac3284d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x11620c05803)) (.fork (leaf 0x14227c48821) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11e648f896688cf0f141df826e813f027c3c98bee88b7163c2cb80bd0b8609ea22ccbe9034218a4171444f97d62ea444f4433834216c2218c283102220dc405442f863a316418b4429896212b413d441d84522fa2207cb7f16622f22202c8e911d62ff2201c999195626721ffcbe301360ca408943fd95722aec13c43fb9352268c13e43f98a7a1a021fbca5f14b22ff21fac45508ae09ba1f7cbeb0d6e02b415c43ed8d6e1ae445243eb828e052413d43e59396273c13c43e388a6114413743e193362fb21efcbe309fe0f3e047810e8793111c222826e8657272419543bb882a106c13d43b9a0d641ea17bc2f71dbd0ede17b8edc876b0bdc76d412f825e37ca1d9c12f1be10ec60978dee875f04bc6f643ad825e37aa158c2b11bc90eae1588de287530ac46f043978562377a1c8c2b11bb90ace1598dc6871f0acc6e243878566370a1bbc2b31b810dd61598dbe86e70ba46b1437185d235821b7c2e91abd0db61748d5c86d30b1c6a042df85be34c21b3c2df1a5d0b861708d2285df0b8469042b79a260bbc15b8d0486cb0bbc680436397c2251a1afcbe10ed10d1e5f08766868b2f743ab433d97ca02cc19dc52102710cd64ef832b94ea292a191c7c111b50c86226826e861f0e9420343078ff61ff45fe4083810609ba181c2810f1a27543c342fb827a2f9217bced300023b52175c8ad115e22c4459827d137e270c5fe42e3844a2fa2167cbe5027200bc09f42cd811e021a161cabd157e09e205bc7a5016e2faa159cdbb050636f2158cdd91bb6068e0d18be8855f372461c8dca855b37d46fb817983ae2fa2097cde7050e37a208fcd8f023e3642005c00b1b42363c6c8817900160b941748da1025e354c6b18d750016368c6bf8d8882f3359c6178d68825f36446c78d49184a352a005c2f7025e0ba46b282e51aae0b8c6a382df1a6e05e415782b105660b0c156800b20f241dc663400b80163352156c2ad19c50b0e1668cec85670b0c67d42b18566342a157c2af1a3505e61678d28825f0ba417282c705be0b846bc8d7b1ace35a46b18d531aaa35246a58d431a62348c09782b70562340c6828cff19e605e4678412f9a263434687812f05d50bde6bf8d8c85df0bbc677827f19e10bbe1588cf285d71f4c5f242e99ab20a146ad42e5858e0b8c6a242c785ca0ba416382b70562345468b8d0f1a06341467f8cf302ee33c2174c2e11a490b9616f8d3285c70b8c17082cf1a4d0b8e16f8d3485c334740018d1e85bf34ac1408d2c859f0abc1638d18855f0acc1578d0885670b0c1598cf885870b341618cea859b0b34167907720ea3312167c00b19a50b361568ce0858f0abc15b8d06855f0acc1578cf685670b0c1598ce885870b0c163907520e6330a163c00b19a10b0e1568cde856f0abc1588cf4855f0acc1578ce685670acc15b907320e2330215bc00b199d0ace1568cdc85630abc67282b1056641bc8368cbc8567002c66542b1855a3362157c2af056241c48378cbe8563002c66642af99b60ab65ef8cd680172f6c66440098012322400542ab8012321c005429780123214005428d8012320c0054289801231ec00540078012317c0054005800a30340034287800a302c0034285800a30240034003800a301c00340018002301400142838002300c001428180023004001427f80022ffc001427d97c22f745fc427b97be2f6c5fb427997ba2f845fa426f97b62f7c5f9424b979e002a124cbcb001509165dd800a84832d54005421596a2002a109cb4f0015084654e800a84132a640054207952e002a102ca950015080e4ab800683e7255400341f192a6001a0f7c951000d07b64a6800683d7245c00141e9922a000a0f3c91300050796488800283bf20c400341b79052001a0dac827000d06ce3da800683631ecc00341af8f62001a0d6c77b000d06ae3ba800683531dc400341a78ede001a0d2c7470005064e3a2800282f71d0c00141798e7e000a0bbc73d000505d6003873b000905ce0038735000905c60018731000105be001872f000105b6001872d000105ae001872b000105a600187290001059e001872700010596004871f0015054e382800882a31b5400441378da6002209ac649001104ce32380088263190c004412d8a660022095c3bb000904a61dc8004824f0edc0024123876a001208ec3b30009042e1d8800482130ebc0024107875a0012082c3ab0009040e1d4800482030ddc00040cb86ea0002064c36f0001031e1b68000818b0d8c00440c3836e0012060c1b5000902fe0d98004817b06c400240bb835e001205cc1ad000902660d58004812f06a40024085834e0012041c179000102060b9800080ff032c002407d8192001203dc0c7000901e6062800480ef030c002407381820012038c0bf000901be05e800480db02ec002406b81720012034c0850001019e03f800080cb01dc000406380e60012030c0710009014e0378004809f01b4002404780d60012022c069000900ee033800480630194002402f80c60012016c061000900ae0188000805300bc000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2fba29cc2890a7111c62388bee8e6b0a04043410d821a2f8a08bc11717c5043e0878be2822304445f14115822a2f8a399c27f006508ae1158be8877b00141de4731850e06e2397c28d0ca5089e1138be880eb000c03a472d8506202a15ec2bd17d50afe15f8bea85770aec5f5436b800e0daa160c2c117d510262048bec8e570aac5e4441188222fb2203c40717d91ca60048bd2827704ec5f2413982722f92393c7ed17c91c6e14087868e2b1fc45f245cd8fce2f9225bc0090e290e1e2e485cd17f50b865f588af096d035e1c380d71b5e36c46d38da51afe2f8c0a78be51b1e36546c182e106df359c3e28d6881af0dbc6c7871b17c635fc6c182e11ace035c6b4472587a60f6413747238d860684159472197d20654119822e8e3f2f941ad8055027111d621a842908e915262a4826e8ddb002437687148923018c01d8490827f04fc5f246e38dc634421b7c36f1b311a3e347903e8e3b1a3c81e471b86de366a367c6cf1a7908961128d4c8e332fac059835b05710a961508c3b05491c5e5f784f91256282a221c28108860242389ce7d116a39fa388cf8514523e1a387ca7917c91c361ea8a4c8e173ae41a88eb68e133d0c4d58f448e0b227c5f5470397c6043c614810c8e030e942dd46ff834216e237ecbeb05820ae42dc806f0c91017602e876317c903b607686f5063d08b61168be88df72dfc5bc8bfc8df328945108bfc8ddf2f8c08b8c1102251bae36182b8895f18c40e085f689571d3c4b34359906e20f413c435186a20d645f588ff17c91036196831486e309dc13a826e86d31e8c3f342e9806e07da172c40d17d90b1e41f884104f10ace31b8696856309fc3a442af963e25ba0a1cbeb103e22bc451412f93aa274413c411f97ca0bec6118142823712bc2558bfa81eb293c6568a4a80170abc375812f05620b7c6eb82b306e20da400582c705ca0ba46db8da51b72359c6bf811b1ace369469c80f517c5046e6a08d55023e35a46b38da71b4a35246a5811b0f9e2f9208fcd631aa235846bb8d89023e36721b4c3691ae235fc6c343719afe0dc46c48d9f001636e2375c2ad1c010abe70a8e130dd60abc70246eb85be374c1d583b3071f0ab46ff42df871e1bac1b78d9f05be0dc46c546eb9b6a0dbc6cc8d8f1b2236cc6d38c331b490dbe16f8d7f1b0d0b8615b8d6c85bf0adc1b48d72856f0dbc37586ef05be0b8437182b68ddf1b3c69f46eb844a353a371c6eb0dc62f9468687631a1d1bae5f68be91a1e017c68646e39a1a017468746df9d8a001c76346d79dfe001478046d58daa2f947da85271f651b567d985231f691b4e8078b2920211a3e81d868f20711b4682d82ab20b90dce831800920c90dc61b48d7706e608941728d5286d30dc436886cf06d11b461128d508d9f34e45f1809d1a751b3677983a71de10ae615c8bea8d97065c119822c84532fa411b804d083908966a480b51a9502460488086810b2fa4112808504511b261cf83d306f107b64b4896f0ea607b413e46b9916222bc1fd43c780020f1c35c46c7936a2ff2360cbed132e267c3af86ad04fa26bc5fe46bf8f1a1e3c5f18bef0d1613cc1c1846a8d5b26b435646b987020de2356c9b304f90b4616a82d117f518be5f586c30c5e18965f586250d4302ac13d462f97d60664317432188920c8234ec49d020e128a34bc3a50b611a4e5558aad04f1199602b84068ca3061c11981fc8c9f0964043405d80ba2fa2326c6010a8e163a325c53f0b2219262e185c504f5191e06c80dd04dd19164de89c704f9190e04b80c30b6d190618a831f18ba236a31fca0317dd18f634585450d0118be16482c08c4b0ae415f809705970b2c13d461d8136043a2a1c5431611186658f8b0a853f0a7c60d82a28c2f0624249461586a618360de842e8c0f0e945f645fb873a170c2fac5bb187e16d2278c43909e117b65378a7b17f9134635d84d08bd727a43e38a4a8bd3218442e8bfc8bcb2fa45f6852f0c6213742038225020a021413d448393d2120a2f0c9e71499177e55e8b0a8bb325d40f2896a8ba730f411545d195de2bc45fe4035806a2f8a2e3cab7156a09e2205c40b17d916be7188e468b5729f452b45a98f3222920a0c14117c916965058bee8a1b14f428645a397d208bc61f841c8b3b2f941a981428b37204c405458ba0460a3481244c5869613122c2c5450cfd12ce7c284b31f0d15d65f2856b86b6050a2b4c14317c9159621c8678816f10e433d40b5816a02dc5f245619ec23dc22a9cfbf05123f02296d0450a5915463468678827b2f941a9813c8a6f153c33a453598ea19f2299c8a917d514c62a286768a5f2fb4318840a899f133c827452d899e4132270c4e117dd148e544852317d914ae5cf8b9517f91436345867e8a0f19fc62986748a0b2e7c47d8bd289e31a2c33c44ef8d2219ea270c46f18ca11c226ecbe90c62107226bcff50b8e3fda268c25b0d01133e8248297209513264f3891b123112fe593883b1619113e4f284be856b068c15a844e898b09b418944bf93c609e2117c22f17d112de5f588a91946228224cca7d149d12561308314889f113c5f544938b2631942ca448d84b61232248c1a10c5208c2247c99717d91236346867c891716dc63585b8890f277c53a8a54890b2fac43f8ba7113d120e4f3827888ff0a5c36b447d86a60c72227c87f089d) (ReplayFast.packedGroup 6 0x231e4598bfc8113022439a48c583aa0c4a460c059104922f61ac8b0a9177068c38248b98f462f9245bc945167a1cf2455d0190c72406a454c5bf17f5229e1968614914b24fc4908aab0e8d228e458827c91431e44506489f8b7e18842dc489d91621e6c3aa474d8e9a0ac244dcb1f113324ac0d6c967035a25ba44bc6910ced224e30084ae91231e7c38d461b8c3617da447c325068610ba422cbeb0d86068438c462b908a2faa06dc0db01be09ba15fc62b0c621d0a15ec2bd187a0afa40fc81f0ec522361368832911702d405785cc91132c64589416397c600f40b18110910f07e461b81fe910b2fbc1c484ad08e5049605a81250b99071e0e3826e90cb145c06a84ea90c30d2c18f485f907220d413c485d8e9e0ac242dc5410a7e09ba42cc0370c39215e0c0819d0e6d193e22680db0c9d21560c081bb0e6d214e5f7878d172621422cdc8350b3521465f7892b081d213e13e83fb12761cf2426caa5154e09e2425c9210e8d2126470883b11b521163cc88b1108714cc64c875490572a94415483381c21fb2418c23d048610a2417caeb15da09f22e9cbe90ba61072416c83b16422c52415c9250f0515262a385488c3b2f8c19c861c90532fbc40287f7012a1382413c03d0c91209601b80df037e1cca411c3a306f1204e0c481fc901f236c13688f717d5202e35d8675101309cc138826e900f0e0c1bc4805846608dc214480383361cda400c5570aaa09ba3fec611031a1fee0fa8c4303ed1fde119823704f51fd604d846a8fe320ec5938b0a8fdf1a2c34047ed86960cb40de831e8c9f02c4046864e8fd71ee438d47e98a0629ac5f747e787b60f7413747e597c6010c5328a5d021e1f8e04d8bee8fbb2abc3ecc93f0e8d1f4e7c78f9109663de47b18f68881f2fbc52e863e8557298c15588eb081d1f465f18117183a04423e7cbe302ba1ede04a81128f6b3a0c74e47b38d8e39b21c8c3911c8d0ab61568e228f63382471146cd9c123872363c6c70d9a3962363c3910d8e39221d6c00117da25044cf895b12310e461c883ad1c650e4615683911c3d0b36140801307920b32156c375055a382a019c00f001a09fc02b846700651db62918a8a810f0a0406c808f04d6021a15ac0b506a20ad23b5c9050ed91b065db89488d1f2f045a4458b97822a32177cbc10ed50ade15b8d9505de1b046d64375856e0dd42c58d968a4f149c34746d58a4e1b52367c6cf0da91ebe7f990008f5b3fcc7ff47ab9fe23ffa3d4cfd51fc91e9e7ea8fe28f4b3e8c1d847979f063e523c9cf811f291e3e7c18f928f173e047c947879e7e3d4a3c2cf3f1ea91c761d48f2885ef3a8c17b470b9d4a0bda371ce7b1d1d1b7e73c8e8e876739ec748400b801638fa1d5c00b1c790ade1d582b71add0eae6b58d8486e7414c1b9438fa0a6415a06bc0d71c4d0d9606b8e248017035c0058e2885bf0d9470640d78dbe0e3c1d983ab01ae0b7c6ea46df86ca384236bc3651c1d0dce82a8372899f411c267468fa06e1a3a36ad0350d1d1b4e819871c8da340c438e4527a01a149a367d00b0a4d0ede80383b6876b40141da43b19f620ec21d7cfaf075d154e7d685530daa3ee22a9c5531f890ea677783a8872f3bb41cb43779dd60dda17bceb505ed0db6759836c86cf3ac41b346cd9c8a1b1e71783ad9c360e461568e0686eb36ac17742ad8d820ab41d683911b9a36a41ba42ad855a37e2360cd930b1735ac6c0422599fe08921dcccfd04490dce1dc83730da241821b9c37320d10ee61dc858b0da2417a2c5c37320cd149e29390210da6405a293c58b20550ede1db901f0da640521dbc58b20510ed61da901d0da6404a1dac58b204d0ec61d886d51f790ec62a98fc8875f0ebc36a8fba875f154c7e343a987520ebc3668efc875f1b5c78543a99e1a3c5a1cbc39707521b3477d43a98dae3c221cbcf0d1e290dde1bb83970d9a3be21cbc6d71e0d0dde7868f1285ef0bdc1bb870b1d850dde36f8ed086db0edc1b6870b1d810db636f8ece86cf0ed41b3870b1d7d0d9e36f8ecc86cb0d941d880d71ba20ea21b2c2ad1bf90bbe17783af072e0ddc6e742ef855a37ea112c36d044a1b3c1b382ef06ca1b8a291c5230a4e2f92356c8ad17da22c445988af0d8224ec13e875f13321ab4363417d850607440cd817c8f0700044a089188e2f13cc38b478185020234043477f964e2c32380c6b50e011b2600086c88efb0a0c2a0818302f91afe22a86be8ef70a0406780ad010d161634585848ca710e434584f118b219fa2cdc2830b35193e140864e8c2f171430b461f8502023c21d80868a0b0a0c0e7819d02f9132600084c88013002428245c98c3e0a342e484210ca51de62518c6b094902460728281015e10ec12f809086071f1c43883028eef01b403e84a08eeb129c61184a08ee7293464b8a5486330c5462383188ee3042c094859283730a1c2e28197046606240dc476f83f230d40fd47698cfa31e433c47678cfe316433c40cd850a03323b1c8a717d51d5e4518bea8eab22945f5474991422faa003c007121d11ae2358bee8e8f000448c4745852e2ef23a1c99717d91c1e15587068227044c5f1474194122fba1bcc00106f11cfe001878085130a2454f440388062fb239ec99f17d91cee4ce8bec8e7326645f64737850605f2234c46917dd11b62368bee88df11bc5f7447388e6))) (q (ReplayFast.packedGroup 6 0x230e4e98a2a917f22fc461827c84a703945994061865a07e2027c04f00c20432128c25104a62fea599c0af0e692cc606780d104dd2cbe5378fde965b18c4171472b91c62cb439547e394ba1f8c5814b2b98c211ba58bc6290b712c463e487c704f12c3e5f7838915e5103e04d809d081d2c1e09c8c2902752c0e5328a5d08dd2bf65d48b7495f30e9c3ba4af78946319c2504af397de11cc60e846c95e30e2413d4aef91ee1c12297c05b0a5d17965328a4c80c72fa42f28bed17d20144318840b00c6137204ec09d17c52bb64398b8516e92bae3148be895d321fc5d38b7495cf06742d84ae392861d1a570c7dd0c4e2fb2557caaf10952b665f4822b182a08b256bc3390539179602d85e495ab06142c74ad1964e2c52564c02d023d2b1e5328a5d08d50316062811a958b0d6c1714ac18f822f9255dc7c1123324645f14935926a132254fc18f03f5239647088e503f101b617d806d02711a763e48482859f2a6c167869d04f52a764b781ad03e609f2448c7bb11212a6e5f28147015204fa30dc10f00e604422fcc5f90c352a6621a80e10a26270a54bc5210166127254ac1f7017207e205dc29d01760a82548c14b029a2fea546c12b04f514c6058861e80bf1a2c298405d80be01745f64a8b839207da281c4f30a0629521bac2b706ea27146c74a878f7a20e43b0885c88d32fbc543846895132fbc04d8a450d3e2a1e639846a95031a442354a0b94fa1f0452544cd94ca148c2668a5492072fa40cb8233045523fe143827c91570e343a342df920638645f48e0504760b7c7108e348f4b23fc3d243b591560ed22a9c8ff0aa51b5e48186d686ef23bc1bb439791de0e5a38ec8ef0e390ab648182de844b089448182ac81af240c06b47b3920608943d94375920608941ba42b79206089415b46c7920608943638e728d9f22ac36745279156149a36ac8ab0da90ede45583b68f53282c3d447a794161e9a1d7c8ff075d0ec647f8fa5076129ce5058fd094df282c7e9492d97c603542768112871b24b41c68bee8bc7178c5948b0c94d71eec4f48a4a94d30e8c24e4a6783ee011c0fe4a61839e074c1374a5f83420b024edcbef04f2276c48f863e83b7076c0ee826e822b0454607811294b3250448749db93b2276c13c4a538c5206741714a5197ca035409f47fd80820ce43fe4a4997de10d421484e0948b2fbc04d869f08d129061948318947f2fbc27984e092a72fbc7b284b312a528ee0ea834b06350e4611289031c320e4251cc339021d28be53a8a56945b0eec1cd8410945729745264a2997c6044460d8114944b1d6c3a582b092c306344b049278d3e249a4b0c0410c2208023d7c8ab1fde25843d786d5076e288e26786d10a5a2822510c749193a1c1250dc2c7161122f659388bc943322c43cc87568757038419486f506310d9658f8b128017240c1d5800b1c2e08ea005c3650015282e7e585591f99240e6e4818f1b9522ae4558be8844b08945f148ef91de240c5f748ff91fe2f8a504d05906e5281e3dd879d0e350c5e0698353062d2816036806b022507be3a784ab03de25a2501cbe301ba0cb401b810e9403189c2d849ff806e1804230c18d03ed117e0e489b48097118422f810e806b012c01a87328a1b1ad428649fd95f22bdc13e46398c7218a458649fb847227d627d850117f527ce0ea81d71615204e119881293e329942798772914f034c45349ef9292221413d49ed816a1e8c25049eb974e2acc5ba49e58a4629e425349c78c7218a45894937873a12b43ba491b923624dc3a349c59b4e053c6d249c389e613aa071c0e301c229324e0c7bb0f7e09e24dfc2790b8e2084218489d913a2faa02bc057136926f65548b74936b00dc39941a98e4e06a42e649b397521b1425349af806a012439948eb8a262fb429183fb11d6213a111c6290bed087e111821f0b7124c658f8930935b2ca44b449a58706267a4d1cbe900b22fa431b81a103a60b8a4cfc3a106f126762f4873e933719242454089814a02224ccc6a7132f1a0c340498b8ebe2fa41a98be4930f16c42dc839d1307030413d48d791ae25ba211c42304f525fe35b86808147028c0444977834616e2462c34b1189258626b8ffa923b24743a349278136249a4abcfe91ff125560cb85c5091522fe73e88bf1cfd254e7b48f791f1516a65f583fb0d7216a215bcd7f056d254604a87f68773010c08742258772010c112494f837a251a4a6c113021e1ddc022827a9297044c022810e92932fbc04a84b109c108ee715823b1c59130e7c284c31f0d251e13d87f7007a221a45bc8b717d924e62da8c690b7124ce049864892632ca448a492f81260b741524929816a1c12493c18d0539248e3468680923305245f2480d86b2203248bcabd121d230e73e88c31cfd24560c68594836b1d540da870492272c9c58541af8b4a06bc31f4911874616c2487c91f0e8d243631c8be892170f5c1e8826e84d709a4135826e9213097412f826e920f2fb439c8ca907c124163af8738862f0cb40de831692073b841c68ee292030e0c13748ff9f4e1fa47d448ef9dc224b477148a98b8222a2476c331064a2fea406c80d0e5923ae5f685230a2e100c3af8be4918f22b446348d7991625b240fcbeb115e207a157c92b055d23563c68278919b00f413d409f813e043a465c3a30be923265f283530271) (q (ReplayFast.packedGroup 6 0x2f42573c801074a2b9a396c83f0e592a2e5f7838b151128ce01b8a8a91ff12f451988fe88b709ec1c4845a95e32f8c0a48c48877b2bc421483bd04f531c625880a90ef10ef632483bc8e73148c39c4c6f8ce619ac18a4c6b886e09ba634c0bf04f5319e21c8c6098cb27045be4c63893a31cc24f4c61885224dc25180a904f50d9e0c1858e80f311ac03c8472833f067c3be433f867e0d9a1b6c33f06d91c2e19f870a85ef0cfc17b4c5f8d3e06342c68c7d0b1d316e137818318b5317636180ab094123fe47f827a98b7216c3248492872b0e541bc4c559566314e59e8b1292a303845f140eb81d60154399438588e611bc1c289508d0b1a143448c0098a30e9438080990b610c6e130832906353136344870698971bcc46241c597ca02cc0e24c4997c600f43e8443d887a275c5f74afd93be2bf2623c1a10b79282625380710939262e19388608f2f120c14189a48e232fb4201898b109d1b461338453015e1e020c5c18b0b8a1652367cf691efe1e5c3d287ab0d9e133c504852d0da20edc7fd8fed165e2f147c787d30e223dd2615cbe500b6047a561c68d0d6a112c130868094772ca456185590b1d231651d8c2b118926de7a189b71e89239e52e8a5491bf237c4738bfc988b1f2419a4a019402189c61ec0990b750a2637c8288987302f42cb4c35864e0a8a619c90d167a2872262c1d709892e660538b98986329743b94c2f90ee21e413c4c2d97da18dc02d840698532f8c19486ef97c6051c3774c2590421cb2611cb29161530863e382c6983f21b44f54c1b8f7e2f3a60bc637143930565f58b9b116722cc3ab433f9d520cfc75340d781ae38647104c139eb23d5c21e89d717dd1ffe3518b8108dd1fe63fc87ff04f93046021833903fd1f964b587e512dd179627985e4981b2f8c194861a98171e8c0d44c0989d613dc2768bfa820f040c0838470980f04ac0918470980b29745328b03023a11aa1e7cbe304de036c1e74a1d8d6e10ca02bc1cd00ad0b3659882cc8f7b02d41d38a1d0a4212723dcc7b90f7a09e2601cbed00b6146c2034c01847208d45fd4bff97122e2c5cb80cc97f32c4c64d8b0897ef1bdc0ea831e97eb0acc31b83a518fa16ca5f9c02f00a6089a5f8c37117621cda5d7cbaf0e512f9e5d3886d170626f25efc91f025e1d1a5eec00106e12f6e3e284831495218612a886097b30d441a5875497af0ca4323831497ab026c14e4bd3887a274c5f74bd18652038418a4247847e091c2144bcf93be29e4525431b862a30b418d4bc18d1a19f2371c6b50ab20aca1d9c6e3076639f473f8e751cd2316c7334ae197621a2c3b34a6f887a10d452548ef94ba274c52b487586521ea6130831e8a0b1ee43de82c287630614282437787621ea21b3c36706ed035e06b8e3a8f5329bc3d443a994de3f821cbc39711de0ea479543af872e3c92079cfa1075d03c607880f28f8b03bc3e28be4867f0cfc5f147c381de1f0c5f241e583ca2b82427c84f17d9203e43a883b11c2203a5dec01517812dee0b78b7a96872af445549a58e4a09bc2a48b42887f0f4421f89a4976f274c5764a3982de2ef24e6c9cd176d1fd65f7869f0fe9286650c8bea92c30ce44b0405781a2015a3a8cbe30ea228e2529c1d114a52f3629f89a4911b1bd444647dd93c61f723f5c8710f1a1faa42bc1bb10ad201e29f83a3100d1bfe35b86fe97972f8c27983fe859b003416640e982e203a24dac05513690dfe2aa837e912327844484aaf93ce2aba2a3c547086e0e0c364445f81ba117a1e3c53f08920e8c1e3486f90de204441a872c979321c43ca87890fd520ae4e8882a8f631b5c3d84bc786a223dc21747b78f6e2f8a5d5c86b175528865108bea978b3e7c1d74bc380b21cca5e0c801133d2eee4e68bba81e703cc1374bbf902a1cb25dec16b1396250c5bd4bbb85862eda5dcc26d12fd2ede5c28bb685430ca41504bb790da2bf25d8c54b0a9a09ba5d0cba117c92eae3c68b4a974301542ce4b9f8a3613aa4dfc0f10e6903a60b6816910d226fa072c0e501d209ba3d3cbe5027e30540a047a58f4a1e9a4dac0d1037e26d202ec05d17d12e665f2813f182e15a25cbc06b00de0a82377cbe301261bba5cacaa1167a20b2539cf8b0aa729cc7cd85528e1b2974386413d97ca016c09e42bd857a2faa5c5c07900fe0a825c4c07300f60a825c3c8f711b521f643e887b04f12df653e8a4a96bf2db45268a5d16bd2dee3498b73924a1d1a5b8cf4318e23d12215c9ab08562fb25b6c9d716d92dbe07a8b6d88722fba5b5cbfb0c4608e420e4b5f88722fba5aec05b17d119f633b8c770cf92cb65f481d516592d663e487c70b8d2ade41f8ab716112d5e5948b12839317140cc8938838b2f941a6813e82c307140e4826e822b04545f1415b9152056c0b0864896ab2da43b942a3853a01dc15146cb97d6399c3898e711d0d0dd65f18d7f06e901a65328a5d17de2f8c30d8095006e045403e806909c1032e3658be880d3032c034826e96a700f411b820085970b0c3a342c985920b2a5a8c6910d0121662d881090b71037e5f184f317c6037c42c4b4f8d6e096c3b44b4d93ba278413c4b4b93c21e8438d437f888a0dfc1df899e870f052c0a6838707d52d1e3e08b46969310e435d863c86270c6c6158312968f277c53c8a4a85cb2fb41728c6708152d0e1cf8437100d) (ReplayFast.packedGroup 6 0x1bd456142dd9e6e24ea149c90d062a138c51d818d0a7a13b434a829316122afc55e82db17d2188431a86391652164c2d385a117c60ce40708333037606fc10d8c43064207d401e859f0c9214243bb8bfb05ba0daa16dcb1111850a4e18a84e3147614f44868ca5107e2fa435a86210c6e18d45f68cf115662af42fd8ce517c6333c6648be306721a540c684ed17ca145c5488ce70b8a06e42c8829305b624b45fd4ccf81aa33245f24695831a183c34d858e89db1a542e0859086672f8c19c818d03fa0ccc2768c0094772434554836489c70c54486853d147614f448684e3194a333a271c3150a7a243427186f519ed28ee2838a5d19ea30fc3b98a550f8a148c5f1818d0d1a0ce451d8591194a17142e18ce717d133de346818d19ea30fc52e87c10b22337c5f185c50b862fa419c8ce689c70c5429e84e2987f2c7c67a87c70f9226fe3498b1289c71f0c67a844b09c6208c5f48c3f137e036c5f14cf594ba293218ac315037a2fa2679c53d194d0c56679832719ea0c5413044c19f0a3e1c25cc4b909822fea65ec041197933d629e8cf3194e33a40708be28a0f1ad4283493382be056a276c15b09da24ca2cfc5a10b3e17145464cf394ba0c9c37a8773149a2f943e2861517d1333e5868c3b199d33c61b28ccf162533be74f836c94d31ad413783e314d133b671a88ba98772c3465a8b088b4f169c2cf8c3a99d714f435e449d88a612722b2c6910ac932162298c8490d71e34435493b9e9624ea19ec35b067933a63e288c299cf2f944a383eb1989339652e8b111499338e132826704dd3386037807f15ed337e29184db14a9313e52e87729513010c020896690d721ac50342519f0a3e1c54484c10972094224ec0af09390aee62782ba83372fac12b819b0e3133760a887308b5f16bc72e4a3b961228ec5864cdb935226b251bc429094d04d67c28f87098604d247fc6d30a5904d651b88fe826304c409a81fc8d4314ac5ba44a7894e128c1cc86a0867f3a6c19f4a8d894e28245464cd988fa2f9266bc0b30e3d15462ac8ab30aa133561cf837899a72a841b240f181e20c7a668cb291625039e07380af0271333e59486bc924b0c9c1308924999b2a8459e836494532ec45e0493394522f8c01e89330229332e3148be886572c441954cc98f8229f45c84cc7866e07e25dfc821177d331605487a68f731ee413c87610561330e5598cc190762b4240cc92b163e2062656c34905f532a61388ca2993f0bbc3ac46c98d9209ba60fcb85183d00ce01c8032991b02cc5834c5794ea295256ac68d15a92e4652e8a56971b2e445c68bfc98271e7c3f5481990322b2a5bec91f15c52d9e07080d30f8a2df45f24a3194621d122f6cb0717c90fde1fb85ec96c32f9454187a30e4d1cde0c28736924b0d4c07647d9924a1f62544c4c304f612f67c284bd1f0d2a1658f8b14937f09944df4729950a1ca22f6c5ed14ad288e49289410e8d26fe0c087368a0f112c28348978882225a451c8a304f9265e4ec89ea8d531aa44cb471187f61c424d2cbed07c2323439e46c987c61b223d7c6830d0e2fea367cca90d9d0e4665487ae86df327c1b783908ac3304c2b0422586de08923d9c36f193e1eca15bc36f056d16be64f85ae8d8f327c1b786c68017327c0058e4f1cc9133e65484ce8a5b32a4296493b98263d7246fcc9f1c9922ee64f8e4a814b304c7af408b814a022c4df4333866608d40fe48af858e2c52451cbed1276213c64683e090672fb454187610e851e5e33f8c570ced1d6e45788a28dab060c39b46bd831a1a342c746ab99521b54511443d84d620ca186c42917dd07de59481f686132e0404d8bee85ff24343148b0885e7034c5f280e10f861d6c53286ab0eb61f0c18682f306220bfc18480e101a6036406e80fb08791aae5f685e194fa293a286ca7111bd10f61d28a6510b62f946568773149e2fbc21e850109f614342f089e90d7a05a455f8797117a221c3558be88d7b2f9442d8cad17de10f428689e9058e0e9424186bd134a2fa40ce877c8d7b1af44f48b27117a21745868b6715662d845f4805d0fc21f6c486872311760b8a35ec88717d21aae40289e50d561af4600475b81b2037442d830906222f0466080e10f86230c544474d8eb61d32660c0e101b2037442d830906221f0c5e08cc10612037406c885b07622fa2660c6470706230c5f747b58f6a0cfa656c6b5195932fe5948b0a997b18440fb4cb7963e2aa45854cb3818609ea657c8f710ce2122029c02f00a6168a28fc51f096d32b652e88c30ee62db433a4cab818202f40ff4b719e5a2dc47974ca9a0821b14821483187f619145f6862707aa0e9428984108a5f14bc5f642479062091c08d42d9916a0b645f54ca784c22f02652c1c317d1328e0c18802993f39041318e4298fb31f433a4c3b8b2e30ec2c94c9d80a609ea641c6bb1905326e5978fec99331aec27841cd885211b20e3c1cd038d021e058843b010d309e2528c27094d0d361a681cb065a034c379831e922b15143468914951713fc5454c978dee231264ac279169a1d1a0bec18502f90dd61ba836f9ace35a41b780ef17c902de35d80b699172974644c12f0ee5321e1d78f3a922b180448a429d813a0a72642c0b10939320e2a286f10896248a63ecc7f0cf531ee5f78a5d0b4931d63d18a1e98e707544304bd18dea)))) (q (q (ReplayFast.packedGroup 6 0x207a132c26510ad109e5f2805b0856109c6564c518d6a3142650c7c9162204bc3a3450d97ca016c1ad850c987f065c58b476b8ed61db23a4c7490eae32845f5478184ce1e02426c7c90f8e21321f3c6f307ce15146534bff81262ffa601c6b117f52fc6358851e9733017402d85cc96ef2fac35b81a10571297e5f586b714bd21d630284ae86d323dc1b443e787ce21d45f24b0787fa2b8a573cbe5010a33ea43acbe30e6f1bcc069887483a30744132819d0e6d26de35a8ae693632f940a38b988217040c08584088d2b065c2e289388a1b2f94290869487cf0f9c3e089d319e90f9e1f38be289d7074413743e7889615145de8beb14ba0f5437889d3071a18c459380e107ce038437889d3198e21d45f243e78a2613ac1f3896f0a1a255438083a50d6a2a34028842d082522fe02d851b180626ac209450d964e20ec5598ae9162a2ddc10a8b3b117e20ec43f87c111ee2e442868322917f2f9443ac1d506a621d2457cb1f154222ba3c2cab914b10ebe7968bed0f0e1e147a18f45136e3cec4d883af117e0db6743836c927f0b1c58345e7837209ea23cc523149d07ae5f58bb319fd07a65f4863703d627240f44293875e342a0f4c90d0bce347c61f8b2903d618445f68b1314ea332452e8b0d17c62fc442082c7127e07a423c848f035a2a241a28c9f06bd07ae68f8293187e2ca448685e7162607ac6964d2f916a210a696c9d5058e2c32695cb1f162534a65f2835301cd349e151827a987f24342f38c3f13a2347c4ea82c71a4a150c35e4d2593a22754691c2c71875348602084f5022133ae45a80b51087210c5f54c3f987e33aa68fc62917d1213e5f68beb10ce213a68ec01b003200744a345e79a3a179c4e98c5913ae1a3433cc53d0d6a19e268ecbe91a3a06f44e98261194e15342a5833317c5347668e8be9052618dc5f68a75064e2e443e2831904c134763148be89a3724ac35e4d199256259a4b8c92b12e10f461e88cd49a2f00143ad499f87a2267a230c33908c10e3e300818d0d3e16621b9c38f06e5331e3e08cc69a2b02a40a04d1386e22ed2688c3db09ce0dc45fb485584c621cc33a41818302215254ec813128d06be0d78a9d0b49213e53e88f70c56083a2d5c7c10b55083e5f683fb109e1d7c20140f39f1603ca0c0c181041e07f25dac0d31769343e06a8b9e8ef709cc3bd4c9386823132388c71117d9228651388a0841308242e64533992614ca426c84d109609e2549cb811a091dae3b58a9289a31a4421c84d0999709842774c3f999630fa686c371065a0c7a684c8670eb62252642cb8115d11b2e35d8c8489df10e4277433f8d960cfa44bc8971902342233bcc810ced1f6655587d885170ce41458702976b0cb40de8bb48d9b0adc3664d0b9e76237e7a788de97bf112c5ef4d09888213ba61fc293121a30fc6848bed17e2303a684c63717d130fe2f3890d17c630fc3858ca5187530fe61f8a5d18761dcc652831b17c9341e1b880ec97bf1ad433a4925837a24922f3c5e717bd1b2636886c88da71b4c3ba4d0595462ba2661ca7511cd323e0268648990702cc3d3452d9ff214b25a7c53d0d1a2d3a5f8c7c71a050fbe13983ee8e83297463d8c8f0e810fbe5f5835b07dd2f7e14986f517be2fb453a8a5d14a92f7e31b8be897a32ea44de43df86fe0f7c137499f88aa267a1c2cbef09fe0e12573c013001e2b9a4f1c01700262fc2166c013002a0b3238ec17117bd0b2e0b5816f059507964f181e48e1709845e843b18a8209741d843978e160e5a17bc2f7072d133e385871c871f133c1c740a5814a3dba46fc0a51ed9035e06b88de86db3a841b648bb9c6e22ea073c0e717c92f8659e8cc294472a9451147d993961f621a6c26d06992ef612d8c82862b14f418a4b7b82d62dea553c0111779294e29d81c10c02088a435c9d510d5169e2a685a689ef1b6c27b44ed954e13b2019c0d100651b4606786d0887f14fc21f491794a62fa243dc9d9122d166e43d8aa71042166a403c437100d0d8e1d38362868f01741a3476580ba2f843b245d7807a052411b804d00e917562ea85d707d532f62e38cbc83ef00dc0df81f69a0729745174cad97ca2a446568bfa9a030b1c5864a5197ca2a445284cff90422bba67ec08d0ef52bbe5f587a315dd0e4e346867686f30e4c1bc4cfb87d60bea4c5c1bd131533c60df81bb04dd28e651c82c688af115c6784cf990ce236a67bc2b900de0b02678c3f51762169a3dace870f69333e3468bb10ced22de53a88b690672fb44a288328cfb1a2c33e4cc794f22e4265ecb7d04f132a65d886bc9947297452a4c8d95e210a2607c9bf187515de2b6857703f707f460781fa85bf0b7c45d49bf963e21044df4c7f87d61e9a5dfc84116f60b1a0d9c1b314192a3e19681bd0bf6251a369c39d04f51b063608a8e82c315542ab816106651a1e55483648a5b149c1da84cf0da60e3c29683728b2f165c61b859089ef183c34384f6976b0d4c18f44f789ee0d043834b338376328a487c90f058d2c1e2e38b08958718ac40f827c925b2ed45d3844b18f90cf619e8be490d3023c599458b8b161db23bbc59317c91a566468be48b4f06ec65445a186b604e22cfc26d0dea31f22c9c0b306b62c1a2c6c235198d0d7e02e835e89db21a45df44e38b2631fc2c6440d874e318a1b5c32d19790cce323840c862b) (q (ReplayFast.packedGroup 6 0x114c13b80d90111220e4f488828a672fac29987628fbf0d443ef43d787ae23023c2c9d90f09096612c8cfc80af0f6402b499f8aaa267a4e7c9cf18251c760b5871c8597279c1654b7390820b1c41f812f16e536161a888f70571335e27284e713162fa2004ca7f16760022444cb351111320e66b8be48867243459e86c30865309e6418be493071fdc0fd4741967a2a12350c6c30bf5165659e88ae897310a461341fd823612e43a08bee820316544c181fc81071bec350402b820200ac0414d839392340a6c0ca9717c9047608e8bee98d306a413e4bff845a00c4634411d8d22096c5f7809b08d611bc05d811d17fd35f61c68596988316ec62085b68f6f05643db4c498a8a224a533c3890b2d0e3e29d827b0c920e241c7498394ce260a499c0510839056e5f48353045105660ad893302b219223dbcc490f6e19226bdcbe50a36016c0364d79828e1eda6bbcc07020e16da406c81d101920ce5f68b3d106516461c18590998f27246634d338ba608b40288d329abf2acc6af4031845a00c41714d7587d60b545484d738f8235c653e80f498872cf45ac8b0883eb0ce40c68461188607d24dcc9b9161935be6648d6d9886089a6b5c4b108dd094e047825298db2fb431b805b18da30b23f9c5cd029e1fca6b4c5230a26292a6b3c08f0ef5167e225859e9acb20046b1c39b182d35865f588c710ce210a489c83b1225357e59e8bf8900709540e78185100530f62918517149d16c661e85b097ab0ca4348826117a9357613086910175281e4908ae29107220c5034d5b97ca0534288813e95af0fac1c38ad69a0f341c13d4c3f84f6192461f4d5997d602cc15e4d5786b626c26aac10b04f5252e4a5842890bf274c5f7838910bd354e5f28b3104de015408f409797d209ec3fb809715b135465f487f704f6065c56c42c583420d6c1624d4f8fee08b26a6c05d0e85352e3e487c707f91e0e505883f1082120a1fec3fd04f2120c3c14d4997c608cc3fb83eb1a8f025408a4d4589f622a21c2c805070934b63928d2c97cf120c5f34d438c020d9a68acbe5028e34526a0c08f022934fe047826e859b02bc1664869966226d4434826e9a7b120c5254d3997d2070431886c88e332f945f580b306b61c641674a978d762a5a636cc6d081132e658689b999722c2a213c6b510021d9a175c42713720baa306c32d0c192f0e5308bc29657293c5f18095160511b65f78b2b08d9342600f8019015210a4251406b80d601c42364cc597da29d44a2874280ef01fc03b846c995f09e44e0885c886f10dc1d18774988f12c4054814701992fde300818d0fee07040fd4b2196522c9c0fe4a098a260e9450446ab9ff60edc3554ad589e6343a46acb211615205640a88d4952b2f940a38cc48b432f9405685a0885b02342164a2387121fda33fcb6d13a61ad433f485397de275442944f989f22f8a3efc0b50fbe04e238ccbeb032a1c620f7c1ef04f927fe4438a95193926ee5f2805b06a6148417d485f97a612b4579480b88522bca372c33913fd1b2611b80510ba5166642d85f48ae32ca43008c5482ab2f9432488a9009a0d240aa82fa82fb2dec13c41218a8a2fdc1e183d517c629740be8773149a311c3e18571123e235c4be8be500b6148c318813d03aa23240a38121010a2b9c2118399081105f65fb83d307b2275c4e9859917ee27544e8885f02fa2f8c4708571195e1cdc5f2459997d61bcc40545718f8215c43e08be500b61f0c58888c9050617722b8c52117c9109e46389bb05d50f9e3e08cae82fb15145fb83d307b20f540be88c30e1a275c2f8839282fb14ec5fb83d50f822f9402d8be30f921f1c3e183c314ba0f4c1ec83e70c6216644e98c470a461b941fe817d17d62a4c3468ce30d921bcc141818515aa2c4448f85910bfa1e0c3a388d70ae20e9c204842706c22fc2426c10908111b965fb87c117ca2f8c1ec83e71a71177605787248b332fdc1ea87c117ca016c5f187c90f860f0c52e83d307b20f9c3188ce31a12311c2918d3d0d1a2f0436485dd0dca1b64141818515aa2c44426891f0b320a7c51183a711ae04dc21384089a7b2fdc1f383d90f822f945f18d398c6226dc3644d09825e0a0c3644d078c922b5e1cd85ba8dd72fac0d086ea885b063456b410597ca0bec08283ea884710b42114cbd94ba1dca1f2c3e519792fde5fb8be2987330e42c74bf797ee1cdc5f24cc3824e104a297c9c919850416082852e98130ff461245718ae204dc14f4817902e34225fbc6f30a8a2fdc65389d318612fde22582610de20ca42a281d501c22fdc2fc834306aa144c4cc8c088d670d4c68345198a321acc376440b88160416082840699930d4466440d181a21cca67ccbe31a7217b2657c8f719f1222e3e08cae8893222c30f43d188920f4209dc0a9027534ee0588b769527274c5494d398a46146c07a4d3786c212da69acbad0e5110561cd8415082534ce0ca827a9a631fdc1184d2d80ae09ba68fc9c912ad1c3e02d870e9a1723c437c4c4794ba29521c9cce3072505f65f2805b06b605f42f680ad0e492ffe1648bff04f5095e3618c4682fb095c0be4c47874a311a494c351125133fe0d08b1693c70144205417f82fe06444f140b9817216525d5c7c71755255e53c87c1149513ae7f384d712ad07660ec84ea813302640608ad89993068c171485786a2) (ReplayFast.packedGroup 6 0x14d21bcc37b06f1176e2ac85db197d0eee5f683bb0c6e278c3a54895921a00c243bc63b096d1e36163878c905f0b1c3e6482d80ba2434171481b949e32c452647cd963e26e2276c83f09d91ca65d688fb16761ca23c8c2f317c51e3659e8b0888db2fbc214846c8edb1e0c15d474f957225044554717887212aa375cb271b411b065f48237110e00b42d146ab8d160792340c2471a21194634584390ca117fe2ff86310bed194635d86808c5b2fa411b893287a30e0c1e845cb97de10d4442458b86fa0de21cac37d072914de151810089ab23cc1914387870e172c2e78a90898b243459e82e489572fbc232c68b13dd10ce5f780951ad510c613d87f7007a0182202c3390ca2233403043859a762faa0fcc38503f10fe6198831e87cb1354532877287733fb43d686aa8703185c6c1836380422bfa131c0d50f86292a124ca8b17dd09162fd827a84832f945418368842310e421484a8840f2ec413783e304070e0466a41e58d6a0fe20efcbe9074610ca0d9c12f19c903be35a85368097274c025887910ee077c1d380ef1706206c4e9892b15522b2c025826310e621e443b886d17d606cc4a88a5d0ea61d3c45088d5185e0f944fe81e50a7631020efc17d0e9e2542077c9d312562aa4025826310e621e443b886d17d606cc077804b10e621e443b89d304c621b45f581b317c6077c5f440ef9862328c461895114ba1d3c46b8b1502fa03bc10389730496162c3e641df90e621b45f58263192e32da0dbc0b10dd506ce4958be3107a05e40be8be906960c4c37a8c311946297428688d712e62fb2025ca5d1706274c5f18363049224ac40d8aa91596226c68c88d70956080c02581df04fa1e440d9404b92562e0c40d8aa91596274c120809d17c6010c02581b7040e084438b8ca2836f0ca41dc404b970624ac40d8aa91596080c4e982410f2209f43c681b7086205f45f18329013e012c5c18aa9103624ac5658203105e09f40db843113a605f4122831480970e9c5f1892b0e2e16946188ca3009611944de86b517ca28543ba424995522dd45d1824917d60d944168b150de613145f4436381c233a2122cc311946283c4b983630d821db2120c241141a22541228211080914660ce848a869f0d3c316851880c7018c5f64a1f956a2df2060c0c11939228e3cd8a27143d16a65f6862b103e16a4451484f97d6213c47b881e9833037401c8bc2845f2fa41168c19045d368641d89b89b3f2ad45894d9d97ca1e8c53c88f70f821c9a1d5c26107552e1e43f8b869b370dc43404d9993ce27a41ac8b0a97e31ba45f845d58baa2a42383c3310e0d2ffe5ff819704f5365e5f784f31491365653a8d939392328a36ac2750da9227644e83fa9b1b28b45f441cd817607326c5c09b1ab9362635a8439126d2a163498a849b0f13cc57f4c4587ba0f6c62287e69407280c1e44d838c2e299a61fc53b0c5225545f285fb187e0fac6c0c04d023d31160ce854898370f744da4bcb86e219da376c5250dd9124611b804d029200f42488074945b1f0437987c303962f941a987a8895f1c9425749a99352100a50dc35308721bcc28b8d031385152613785490da90806119818904011c865f28d5304de1c841f5464d87061932298c53104dd266e5f68521074a30b2482cbed135224124a8ca5d1a311c865f481bf06b6015439047b98a76266a3aec9511795072635b853d03911d2e516827a8e171d2c3ae82b085772acc59e8b0885730aec15c431782d6059c5598b3d14350afe4868742834b2cf44ef8a75062e0694385894518360cd452a817b14ba1d0c5f782bf03aa2fa215fcbe9057e2f8c069835300b6047c0a38149010a0e3a3a8c1a3165906965598a4b167a0694584470b862e306c5f243178ea2277c53a870b0f7205ac0b48a5713822f8c5f286f7062e2fa23dccab3167a295c0d28b088e17251453a87b917d21d445f181d50e151ee662a8ab3167a2574584819313411d463e48d8317de311421a89df0f9228bc5f18d83108236245f28bef013636045328c45147e026c622816b02ce05a406a87510f722fa41a98d869b1305ac0b38169150e1ee4021857103ea2fa26c3c517091312242f64d818f9201744ef8a2f128a29d4158895f167a268241cc83910b919de33b867a9acf14f4533c27b0c92299a07dc1a303421c1207bc0f701f611aa6abc5450de6329a3d4c3270f51346e1c68d1a9a8f0b0c4894ad588822b52699ca7d11dd348602e89029807180430b4aff97c60fac6a3827a8f2b2fbc3ca8438924f0ce4493479590762fa465286010f122fbc3ca842915fe1a2c4f78af314ca0e34544846097ef1a9c601479590762fa400c801d17ed1e260c4823303f51c763c487950e3518be0e0822284ab2fac010801904aa18ba186c01f00322f4c4e9830d15ed123e38e8a59197a0e9c6c08bec8803148c200848e8f971bcc31e40ef97ca03bc3e5434597c6010c1a24d119a662fa2681c3dd1a2133f616387b8901b05b44064bc380222f0a604c16918112c1e0b78b0685170a2c5f14c8593a632125e8c9df17a120665c988188d931b245f44aa59aae2f92503caa5140d095e31b825699272724681417f9a422f8a007c00f02fd0da61b48be483a3155c0e84875878621d2623c50119252df64e58b7c968b24345a245358a6a19d2223c4471acd304e04a8c469183))) (q (ReplayFast.packedGroup 6 0xcf65f78af3067a201420e409783ce040461b86090c1e04740fb8575194a2fa40c088cf121a04cc5f6805b02d605c42908ab310fe1f0c1c6810b089e1f0434e82cb03362f8c56e8139152a152421c8673012e2fbc576829e827324345f6805b0a420e9c56e8409152e3684382812d016a1f543de813906922fda2bacab30d461a2c57489d917dd04060f3883b194a04045f441e797d204cc5f68001091e2acc0fb85df0c32244c5948575071a079c48f8ae90d462fbc21c87c30f822f8c616863d0f1230e43b68789187219c4166802a8edb06ec33888688c7b2f8c29083eb027915d62478ab3122618642ef8b2917d20604486813317da016c000852103ee21fc08e87c30aea10243e082cb03362f8c56e8a950a9218f40858129031a138a31ec27b0f1206ec0df86d104dd15d61d382ca8187030c14f418182de123c5598b0917f22c4c5948ca5137e04060998bed00b600042908ab303ee04745f1857513b22bb457486a30da2118419c818d006e338c5d88ca904de0a8c0808181021515d60998bed17c62fbc21c868b0f121f0c3e08be30a422a5419c8bef17c6251c6468b0e84b715d45f7413382662fbc3c2848f15662cf43e38c948267123c31e8b11091e1a2c3e182bb15662cf45fc8ca517d23154594863d087207dc43f811d0f0a23a43b6869d1a962f8c3a789630f1230b438c8af304b6295463a8c8d100a148c0268549007a0d0417d81a300ea0cf40998ad891d31f042478ab3167a1f0c62a8b2917f233345d18517057632945f48be3152a1e2419c89468e331e241f5463d967a2ada247c48f17c515d62568b0e8a931f043e18abb009a1e9c494811e839b2fbc0e680bb1aa9123e39b8be8867b0d241b08bca852325ac4b4838d158d0a3e0e3854884b702cc1f58575009a31d20fbcbe917d6096c422411d823a2f8a0cdcbe500b60cf208ecc830f822f945d38beb19761b1412d86d1023a2c44000848f17d214346ac819b0e322fb4147829104de07dc629448f8f82320c5888ba717d6123c21c8bef0f0a2fb42868be8891f1bcc4748c8316222e9c5f5825b16ca32ec5d286c5091e18f45f748e98f861f045d38beb04b62e94362844b11d22fa238cc7c1174e2fac12d8c830a1a2fb45888ba717d62d9465d87f114b22d245f7411d99061f043e18ba717d6096c4938bef17d22e945d38beb16ca1b142868bed0f0a04742258ce4823b2fac12d833917ca1c64474852311ce133408e4c838f822e9c5f5883f1a821f0c5d38beb0f822d9414186f30a8a36d46b6844b07c6320c5f44d6d974e2fac3628d6c9b6b15143798ba717d613445f74d4198862fb42868be8990735046414d6d84b6248a6a0c52311cd23a65f285170e31001e4748006986730cc5f4491797d218dc0d0891706b6016c6b64b078f8234ca227c171089e2c1a63acbef0872202a34bc6b50d2d305e5f180db1a8123c643388dd11e12d263798b48959307ec5f14045808a2b22319cabd161512de2948633096d245e5f4805b0c6e2b12187c637061d23ae1d08c168cf31a3433c44278d22109a078c01500261bd40784711976631d22ffc3d517da17fc59e8be917da0fec201805d041e23ac69445ff87aa2fb459e83d517da0fec201805d0fce1c4448b43cb87961bc42fb43c3878607542ff4dab8a9e1bcc6d544dd80b613726d9c1c10046007c00d86291aa136c61ed88069b5f06642e285b49b5b067c1374dab84c227f26d4c6f71531369e59a8b191629262e3c8898a827f2f9428b813e9b4b2f9428b80e1152927f621c89fc965b2fa402d8b2c9a6b24343148c3a93171bd44c54b419ada0b8a47dcb4111f634d21dccb2f0771097612f825d0c8e2f0e1378725006e2f0a187cbed0a260c3a08ecbef023a026c08cc149007a04626d1c1bd08f923365f6851b119936862528775016a1b1438249e397d206f44f1478d82d6059c3c64c8f97ca170c2e283eb0a2e047c54d8c8e9a172fac29988f91a1535ae53e8a6a9a77148c53e85ec8e3b27a438e482f99ea27544e8882e9a23278c66ac6bb087228da65fc9e317d1265e5c08996992b0b1c5844c4d951a16ea50ec943192904265f486ff143a04244794613865e1b743098c4c9963133408a42658aae099264ec90b15a9319e35a8c66992f29c46b0437b97de0dec6164c6980b6146c2f64c418ade15ec0fd4c2f87d60e1c1ce85f4828b051c0548144958b2fa40d08ac483d707ac5a64c2d804600744058bee97ff04bc4734bcb97de046c5794987816a1e743d08be50a42318a39ac08f0e6908b6018898704591b8e58589b90dc52eb64eb844b0ee52e8e0108023003a1a2c6b34b5d97c61fcc08949ff8222186c4ff4b5196220cd22d2cbef139216924dbc637136d2ae635a853d0ca52a2e1bf826e8c0f181c4f24a5f9cea3a2a46ac4410d1610fc5e5474b8d262352213c439084d128e5f68f2d0e120b7203fc26d0e9501be037807f0945289e0ad8d5091e323c446d4a1587aa334a25cc43509710c36055830c941b2cf458949fd8d6a2d4226ac8dd09a9278e0ca8233045d26a6284853892671d7c4d4423180a208dc11848f397d606840188a5f16ee01bc5ff48cd97da0e84616489b91362fa23a8cb5d0ea106c65f287a311ee367453c81b118d106d65f588f70f4606d2455cbe900b622865f4819d113718dc171474b8d6e) (q (ReplayFast.packedGroup 6 0x2c9c586406397da0f5403145f3963e1a4c585407d80fa138222cc5f308b12ebe34a8d06974b2e0c5e8451d8d5e147469b49cb8fbe079a442cbef09fe023c5b8474193961d02114c68b0b46014c1198d6680e72fbc21a888517ca145c114808500e609ea0abc6c3091d05565f2864902ae05521e8c54b07a12c6e0e181c1057504ee4e98c1e80e701cc09d476b966e2c6c58647658ed61d925c7cb3d156d2e1e5f683a518d928de40d8a4f0a46263c51b8bec96fb25ec527458d8b1a0d0408d447397de0e2c345847296e32fbc1c5868b08d506662e2853d03321adc2da456997ca029c0a3856896931ad440085ba968329942798a548bdf156465285ef16112a8e5948b0c838f09bc0e386e490c32a8c43046cf93a62dd21dccfe70dae1b3c7be84b30f1e3e3c3d28bc507712cb635786a517f52a0604d8a8095db18043c44ae38c521ee2563cb3d19892aee29e85fa8bc31f042798a650bc12abe41f8b0a952f148c26c8a4a94bf2fb4204863717d129663c8813c94af1a2c3cb489799c6225a4a1c279169a250c42544a58672063430081c116a5127e24f8c770949291613c82c7184924865f2835318551f2e21c87ca87f31b741fc446597de18043c484648feb2f9428b8c7e8e9f1fd45f746bd924215145f689e70e9e180435e49d7811e1f9a0d3c1a712d524865f68941155d1f7630086bc8eaf1a2c6cd467593ae274c33a45b78b6632042db464f887631aa302cbe514f21f0447b8c0a8ad72cec5d744158c6e016c28d8414884724843ee43f397c6037c32741e78eaa079c3ab43cb8c0a0f2a113c3f31a2a108a023cb711e6d00b6023802d044d02b65f280ad00b60fac067856a94471f045e74a07878a09ba4ecc6f30f222f8c1948c7317d107761c48a44806b077401a499784da2d22327c64f04dd258e291851314a917de37985450bed03be4e98b6d01dd24a63aa8cc90e91244e3958d82919b2f8c279861c802f2fb400b801512162332479cbe50292360214cc98112dd0a5614a8299021d1b3e7b18bef1fce1b3a351cb4117d1041e60381070b6519ee3518b830cf5018e5f2851b17ca2fb45f48d7b00c512b62568be888df10a423748e997d2016c1a980848feb13cc3fa48cf99da08ea340c513003a0e6425c44ad896212b434048bb94b6295a43bcbed0e4a266a430cb8113a62ba225ac7f7096a12ec600484587922f32387cbe906a62cb20f9c70f173107c60f881f312d520d635a85648ccb2fb4392866504dd01fe379807e83a30744406c3e30cf120162918a7518cd0cee02d833a8fff24ac52e896e8fab29d44f08a4a8f7b148c28b8a4a80e72fbc21a8a49110a01cc13d43b393a6328a15bc2b71176386436642f78016035c1d9844f05ed1ec66888be88e431c845f440a59ea2029236bcf4f0149035e06b8e608017035c005436f86de39721bac3750dad0ade15b87b0821304245f5478591e62fa2218c1bd08611df60e08c44873f00541cf476d802a305a103c467040d1d0655a8ae28e571804611471d87aa36a2078c27701e11c164e98c1e89bb13745f446ed98d22f921dfc7bb0e390c364ef830c84070efc10146ab88721aaa36acd7917c50d5e1ab86ec8d8f2e3c395454d8a9a1b52326caa10e810f161e28c1882e305c440642538876094a19ec1bb0679184e6d98be889fb13f43094401921a1002007c1cf001d18f65f28d91138a1b1a30ccb4d12ad16864ee8a068b27296c52745758a0a2e1a1e6c5170b250bde67782f681d72c9c58540398072074c1e680ea8a930adc36b44c183aa0ca4379879110c112562a7862e891f06845fa444f97d6399c3898a5e84a3219c0b6883510223022100c611040108965f28d91138a0892127c3d50dd50936128824d049e13021cfc80110450d9e1938494867b06743be43098d6a30fa0fbc84517c9044e5f187e90225079e5f48351034635ba0e6c64d1a5906065718b108273350c696413386c214a443b411d97ca016c2d040c9802a0034671842c804b00943e08be4812f2ca43c44025812e04cc5f68521091e2acc0fb8be317d2016c0128bef0f8e1f245888c8505061b441638bed0dd624fc585890d165207d401b826f19520e7c0648406804b04cc5f6848f17d2025c2908ab303ee21fc08e87c30f821f1c588819b152a0b1c14188210e5a15240c78025031e2acc5db8bd4804b32dc21c868b04b609ec36888bd16162ca40128789037e2ec2080c18303760d9c51181fa804b2ca42c7838907062c9c13d826f0f1200940fa4097956607dc43f817117d2025c4cb8bef0872040434e8ae917c607341848501100a1ffa080cbe9020208e40e6410183ee21fc04b899717de10e40f38ca517d20604467890d02662fb402d816b023a1f0c5f18101067a0e342278139059507363e18be902662fb4290811d03ce233c0fb887f00b60604652890d0ba62b640d187050faa02d43d38097132e2fbc21c816b02e22acc5f18101152a052434e8ae917ce0c2419c81cd155e199c3de410183ee05c455986a30d3a2ba204bc1e7194a2fa40c0890d02662fb402d81f70aea04043078609012e186404b81e702021844304860f023a07dc2ba8ca517d2060457d88cf121a04cc5f6805b0a422acc43f87c313b221ec5be891f074e04e4204866f0896165c52e8cbd013225bc5f18a95084518665f7843917c6) (ReplayFast.packedGroup 6 0x2fb42908be300e6086c3318bef0cb619ac0de872b065a096c6848a9c812f2f8c04b80d317c9025e02e80b917c6086c5f7868b00e619ac12d80251082070c5258a4d0a46081404b421b983e2fac0128584817302e40398be500ba2f8c1a9883b0622047c35a853d0bf60fac4aa890d0efd07f641d8b110c721dac4788b2507ed02e60de8be501722fbc0fe84350436145c638832285b71e2459485db0c7225520fec1bd03f9086e5f789370d6907f65f280b917de2f8c0fe8523099a098c52585eb0f920b0c10d852311b2292a10dc72b0f1236245f2832300322bfa0fecbe501722fbc5f1807304361f142f281fc8437017405c8be517de36245f28be31a2a1fdc1a985a283fb2fbc336866b0cb60cf459883831b1220a407b40b997c602e45f2851700ba035468a821b0d6a14f42fd8322817302e42918ca2817306f45f1805d017233a468a40b98d6a14f42fd832280e703e45f180b90dd601ca05ccbe301f22f9406a805d0a2e012c0fe88c906a6323c05c80af0a7a1ad44658a6083fb06f45f1805d01f22f9406a85171a2a166c5f180f917ca035402e85171a2a14f435a85c117c603e45f280d500ba145c68a86b50a7a17ec3fb82db03f9170629a8a8e8b372fbc279859b064501ce559805d079a2fac09d8bef09e61a2c2e58be501aa06f42e0811f00e61c6430cc90d19a117061a98be48b4b2fbc2cd421b97ca035429e86b50bf6169467888cb191e086c10b89108b4b2f9428b80d5015e039c3fa821b12a9166e34585ca8a6b1e244aa890d15450f2e3fe8be286471fdc5f2805d06a6168a0fecbe500ba035428b8d150d6a14f42fd87f70b460d841a481fd065a0c8c52e805d1a2a1fdc477832d12f6221c6738043135a1e22191cce70d2a2fb20fec6b50a7a308443d891f09ee112c1d38af90bea16fc0fe42db97c61844020876e81f303e40de41338a7a2aec1e540f990e603e43e0813310921f84525422994962c2c4448a710fc22c8c04188dd064504ce07c8be3065a34745058bed0c6e2f8c02e8903197a2fbc4f88716825b2fbc29e8c510e2d03e60258be300ba03e4096883b01720aec09d8228825b2fbc21c868b04b61bac29e83cb121a2c3207cc13301f214d44398be3170a04b446183b319d22afc01285230d9e1cac54a86c50f1214f4547422997da14345f540b98f2220ec5f2805d0d6a14f455d83cb0c4218d431c8b2906a6047c479814d028e052c1f586490b461ebc05c413397de2f940258be300ba0d4c6228147045103e629a8be3107e04b45f782610d5503de23480f701f2221a04bc05d15662f9404b87650ae21c641a9811e812f092c1968b13012e339a096cbe500ba230c1d98ce905b60094291887b074e261435a853d0eea17d45f68a5f157604b42e085c50b7e04cc6738341195916163bb8523149514d65f28be30ce62ed2298c9490f7113be5f68585167a1b1442744d18b362fea233cc190fbe050a1e5cbe512aa0fac622435f94c61b1a1aec2370b450d1e5f28be306be2bfa025c261009500ce0df803281ff03fc3bd4295852a0fd433b4303932a26346918d2516f50b361668439136e0dfc23388688147028c3fb42ef916e2fb206dc0db0a6107de17987ec83d70d2c6348b08834f18a42a783ca83272654589417b97d62ecc3d088c703cd05de4158b3d09da22bc0b381b282eb29742d240ef97d6219c3cd88b1125102de47d87c117d607ac47b87a3176628bc4278a6314b62ce46b0404b809605dc5f586b701de2c7c05b817b02ea35cc0fb417597c62fb4286817502da322a05bc04b01de2c7c0bb8beb03421adc02e8bef0a6a2abc58589c70326070c3518903158a174c1ae8be50f82186405b8bed0f0613ba05bc23719aa143c6b48685090602da077c17701de153c2688bea81df03bc5f7417780961df40bb8b1f034e1ad40bd86ab10a6303c2f9869313122dca0d3c04b02ee2c7c3be8bed0d6a0e940bd817510a6261c181417b832605ec5158b0b0ab219d20bacbed163e297449585f3107620fc644812f17ca05d44b18b8682ef1df4077c04b14ba2c7c0d380ef11ce26144bd898f12e205dc67a8b7b0f8e308454241a7963e012c2a78a5d12562fb40908875034e34640bb83450eb20bbc1a387c101de33d23bec6ab17dd16262908ac11ad1108e211858915622d4233dc7c70fa916264338b8315f9069e0d581a68a6b156455485348b072aa44e641e59622324a025cb1f17c6017435a844b0cf614f40f286ab18fa21542bc8bef1552274c36789c71032112c35a8c7d15522c7c4e386ab17de274c0f285790a7a04ec2dd83a710a6243c585853d089607942bc86b5119616e40ce80db15761aac5f785890b0631f452981c107961df40258089102d20665f583cd0dfe095c56d8ad315ca2fb466989a51032305c5e48830902f1fdc56443cb83820f2a1afc32d15e105d644c896706be327c1a2417382e605d440b4c6980ba24343514c5599ee34c2187c30f17d931262418a4c976f14f45db4c4597ca0d4c3c8811e879b0f345f24c3997d62e9c2d44c2d80ba068c1154c2394fe308a2a6c1a30a99308e3ed8c9698332fac5d9881e982f333432686bd058d302e4638532981309b43c887ec97f7120c5c18d0497a32cf415d854319312f361ea86f1189104ae095859697730b5c23f4bb788821a2c5dc4b0d9076))))) (q (q (q (ReplayFast.packedGroup 6 0x16c3c8852106a6051431b832d037a347432481fd8a7a1c020eec3210d6a06745fa415380662a2a01ccbed00722acc59e8bf917d600e45f68be3065a06f409d8bef087200942b8868b0f1234744f784f30fd22e3c18b8c48824b2acc15d878d107e120a06fcbe501230134029811e80732fac01c888b01222fbc5f68beb00722f8c19681bd05e623dc0398d1d02a610d43e08a7d0e9e0ec406f875d0706049413789090885054e3c18a0b05b6054a048c039160e2fb201cc03903ba2fbc5f18bed17ca01cc41d8353164e1fc431c855912aa0bcc479809109e6369413d85a481231fc455f883b164e177c5888839058617ac4024039837a077401c8be517c62fbc21a874f0762024406f8900807307745f784b31eea3cb45f587131cce35fc1ba800b0dbe2f8c1128d91119e035c22780391e32133c5f687090f0e3d942b0878b17ca2714702836f1ce20db464388df1efa3e3c7cb8bc506ee08ec7f3900309ae1eac179835311e607f47eb8b2f1fda3fec1db852706e623fc1da84eb1fb6154c4a9893b1e6e3c843da8e190f6507f651d8cb7019620fc42088d909061ef463341dd837a2f945f181dd0a2e035454a835311e607f441d8b270fe218e42ac8955048a1ad20fecbe317ca077406a8517152a0cb452e86b50a7a17ec54787f70f1225544438b2903d207e61c68a8883bb2f8c46183b319d21f243e385230d6a351c54a853d11b20b6c547403997ca2f8c0ee851701aa0d4c1e38c8f00722984694821d043214f4245403997c609245f281dd17c62fac1e583c7007201cc41d8be501aa0d4c64788f30a2e2a545f689d30a7a1ad42fd85f504f60e9c0cb8955113e243417f86350e862afc55e8a7b03fa0a5c359800f066209bc0578a5083bb2f8c12481bd13a61ad45f182f317ca0d4c47981dd15522c7c58588d91185077629e85fb03ba20ec0fc8abf157a2c4407a8523152a09ec4aa86391652062a0fcc83b0d6a14f42fd8be305e62f941a988f305fe2554614827a83171a340c541eb865a010410041dd97c60dac19680410c2206244ff84cd19cd021e7968f75075e321c2b08f2105ba0ee2039c0870dd601ca043c1bd010d04c6340827a810f04c40398ab317c6021c10d8bef086a13cc345805d032906de58d878917de1a2c12d8430826301cc09d8beb010e2f8c44640c597de01040fc40979052221a039c07300ba21cc04b88e110762c9c58586390ab214142ba88db17d60d440d086c305c624445308305036d025e0438be300e6025c5f78435061e055c5f68761026201cc187815717da1d843618be3012e021c5f784f3086a252402e81c3018a156416186a105021fdc2d1832d1a3a251c4438649037200dc46582a91b5903160e1830f012e021c5f183390d862f8c5f784f3086a252402e8d1d018a1924047819503ba251c1ce86a10b32158c2ae82e882630cb409881eb0ab20b0c1408cf10706335c41141eb834207aa098cbef09e610d44a481310ab21a8429a8946861f021c04b832300e62fac5f18087012e2fbc279843500ba070c420821b061e0b0c062809d11050c8e0de8be3065a2fbc27984351a3a0b6c34f89ee82632fbc2798435129234743248b0b16521e244a389ef1b2e0e7432b808f0b3217d401b85630ff5031668e8bef09e610d452484e1046606243c489030372168c098860f0c6a0312187c1950d162fba10dc32d17c5065668e894904b627bc3fb8189032a240a0efc39d0b8616ca0eecd21046606240cacb21138d025e0398be300ba021c04b832d0d6a14f42fd87c1037a14d44a78d3317da0c3c26f8a08812f070c35a853d0f822f8c1968d1d089634cc5f68a090c6e19243804087812e01cc37587c110e621241a8888b17d620ec5f186c30342123c5f68a0b1ae627a45f7821b010e20b453080f98a7e077a04bc07301f207744e98bd3012e0aec5f68be315661f043958b0916162224591819513a62fbc559872b17a60cb43e088f7037a1a2c68e878910be10a413d8b2b0a46308c66a419597d607ac0ca8323007a07d2191cbef0d7612ac5328a3685b321cc26a422994e2164a0eec09701f201cc55980090f8221cc11440f9907e210424180f9012e198c039878317da070c5f181dd00e61e0c5f6883f1082120c0e18ab300121f0443988f7174e27ac60f832d16fe2fbc68e8a4b1ad222243ed8a711846231c5ec87b083bb2fac16c8bef13e20cb468e834b13c60c2c21481dd0c490b663e088c2812f025c5b48be300e6025c4f389e9058e0cb40de8d1d13a62f4c3958789196e02e210dc76105862c220a9c9d317de2f4c2f089ef0d1502e65f784290f821ad429e868b0956244c2f086071655025e0398a0b17da06f404b87c11185025e5f78be3065a18dc68e89f1025901ce5f2809700e6279c4f482c705762fb42908be300ba0d4c2f680a913a62fbc559868b1612217c48687f7037a107204bc0b917ca2f8c03989d317de279c4f482c716d219a43368d8916162ca404b807313ce27a41638cb6812f185c19e83eb012e2cc41c18c5e812f279c4f482c717ca2da417f866916ca1ad45f189d317de2f4c02e8873012e047c68a8c1312920b641a8835b06c20d2428881530ec622a44bb40b980e6274c5f782610d55025e35a8abb037a0c8a039c0730dd602e2039c09700e61bd204bc0b915662f9402e80970576) (q (ReplayFast.packedGroup 6 0x1342d14097963e210441f812f03662ffc3ff8aab12e6212a043c03915722fb45f78d7317ca021c01c853d0d6a2f8c1308353067a2ed40de86e90dba14d461786790da211446a9408780722ae470282ad05be035c2278e19108220fc26b8f971cce2fac389800b0dbe08ec5f68039205e400c5f78f631ae604bc5f28d910d9a2f8c6bf85af0c7a27143d9836d0f6a0e5c3fe8f190e1206cc52e808702de3f5c5df89bf12ea0aba029c0ab09622bda01dc3c517de13fc21c8207001e12aa01cc0f900a62f8c01d80b10072049427984350a1a0cb41a580970dd625240de8d1d197e04c2092c1bd007600e45f1850d01f2002405882d90f822acc439832d00a61cac58586eb04521e245918b1901061b0c345830d10be251a07cc03b02ae00e206dc3d707a2169c40480da8163070c420883b107e00ec01c8be30a1a014c3e084831ad20d2c19689e31a3a3352029c03900a6262a04bcab316122cd44398b850d9e274c3e082d917222c2c5388b230a55014e01c803b00a62fbc4e987c119e9014e3c8819a80772fb401d8d5f00a501ce37a8bb680a72fb401d807300722f8c029809717de10d427989490ae206da04bcbef17da2cf455982bb024a283441f87830d762f94059809712b625746a58a4c812f100c1f085230819014e5f1805300722232029c03b13a6009467a403b97da00e443981a10d86025c01d88e110762c9c3f88b0d0aea0d2c31c85590a0a03e442480b104aa08b201dcbed012e04ec5f1821d086a13cc01d8b07129100ee01c803b196e014c5f1832d02760874279821b037e06ec0ee890d0bde178c30b827b007a0f3c66b880683bb2f8c01d832d0072014c10d81bb037e04ec10e84f30d8606840ee8559122216e441383ce83bb2fb45f1803b065a00e4029821b037604ec10e8b0901f20fca029c6c30342077c350890d0ab22c2201dcbe30276087421a8bed007201cc0e1803b015612c462e8779074e14542848401012a12c4010801f003213cc36181a10d1614f427b86ff08ea227c0ee8c40807700e40d086c3038604ec10e8bed012e01cc01d834b007100ee100890d00a62d5c2ac8235038606843618201121a2fb40298b570ab21a843fb85a30c1e188431a8be309e610d43608049066e046c01d8209074e29f410c42358c9216d41d38a7d0431014e0d086c30402188431a890d17c62fb43c48053003a0e7412483bc80a72f8c3c484f30fee09ec4a385a303f600f4029804906820cdc2c681830eda00ec11a826e849312e44d58738846b216c465403b8c920564454803b135108765f18bed012e04ec01c8d730f06282c2f0832d17a6252410e86c30342077c350855905fd08760de821b85b6251a058c30514c202c46c2421996021d0a104c6c3094202c42cc420183be353a04bc09710762f9401c86c3034201cc3c88b270fe218cc31c8559157e2c440ef895510ba120c3de8be307d6309a04bcbe317ca034c10489e713d20b1c01c86c302762f945e9893717c60d6c03980970a7e150412c8720812f1b0c5f2893717c6068444f809704362f941ad8be311e602cc13d82cf0402304c16982d70a4a27d2104c21902762f8c01c8be500e614f40698be317ca02cc1ad86a1012e082410dc2db043a255210cc13b17c6070c01c8be50a7a034c5f2835b01662f8c6ad86c303421a8444f82090f12032c0dc860f0c6a0b42104cbe317ca0fac10087a7183a32c2100cbe317ca23cc57f413b97de274c5f6813b107623845f780390d860684100834b0fe22a1c2ba8d470fd602d415c4201807204ec5f7853d0d422f8c41d8be501662c9c3f88633157e18e4672895501c21fd20eec7f7046a300445487af177104ee09d8bef160e2fb209dcbef0a7a00e40de87910d86068444f86a117ca02cc1ad8be3027604fc64787f50e32122c0dc860f0c6a35d209dc32d037a1e4446183b311b2148c16d8ce6812f2f941ad88f30d4202cc3618bed0ad234ec13d8daf12aa0e9c15f4039812e1bac04b8beb111600e45f2835317c62f94290805b0c6e17b4054879111e619240fe40b98a82146204bcbeb017204ec5f78be3012e13cc01c83d7156610e4039868b1292096c4148791037a0cb44a7811103ba22240c488f7164226e45578b131082236459d84830f222fac21c8ae907a2003c5bf837104de080405a8734840335841048714812f00e45f180b915661e445f5813b17de10e4345825b02221f04114800911ee22240de832d1a3a08043e0822900122fac47b813b17de10e4345825b037a0cb468e883f1082120c62489f114c6025c4f78d61006e003c05a879d058e00045ee861f04dd08064dc872b16461e246b08429016a1ad457b41dd865a06f402d852106a605143fb8947083a06244868b21162504460de8be51242016c29083530e32186457340b9807202e45f183d703ba0cb40de8d1d0c6e1ad4504864903f902e61008be517c60cb40de80390c6e347410c80b9025a1fa45aa40b980722f8c31b820117ca1f0419681bd1a3a086410d807302220b6c5f78439017108965f7868b065a06f468e8d6682232f8c5f7832d037a34745f287c117d623dc3c883a5107e2104241868b0d6a35a42f28bf518c6068c0cb819d016a2814170894f13de1c54002864f0ff200dc088421b97de32dc41f88410906179409642198f82230a100cbe30072) (ReplayFast.packedGroup 6 0x245f5888b001205940408be117d902065f28353001205941558145001602245f58be304a22e9c0cd8bef0f2207543188547185623a4290833b0ea21c3c26e814f07d602d40578005073212143a488d111f20bac3ad88630ea61cfc040870b132634f2040c66501022ed20a2c19b17de002c5f1871d17da00245f081648113002c379400980162f8c0cd81d500122fbc1968d1d15da05945168873028a06dc5f588f717de1e442a3825d011106de5f6815714fa29bc4f7868a828b002c0ea8be3065a34745768a2d03362fbc3c88039071d0186290805b028900260b28beb174e06dc00581f703aa2f8c1968d1d15da28b4300819b17de21cc10088f700c21e545598009087201bc25583e71b4e23040ab88e3118e2fb43b1854d095d080600581d517c60cb45768a2d03362fbc3c880390449022619e86290a8e2f0c21d861f011202d468387b90d8a03ea0fbc00b0de507be04784e080732f9454a80390da90776057833a836f002c300819b17de075437b843517c62bb4279832d129234746cb808f1b62294c1ee8c5a8337066c1308be30016059437989d3145a2ed40db870d17ca35cc5f641c5952a354c28888a9017106fe4e98a0b1186239c0128523152a0c220cdc00b033604845f6816517c6274c52e85ab0e6e2f920cdcbe302ca1e44005819b179a2c1c5f641b780161bcc529419f83aa18c41ec85f683372f9419681d515da112c28b8ce70de62ed41a9832d1836340c1ca837082cb355c00540a38a7607040d0880912fe0a3c051857682af2994279849882ab3c645f68f2d0e120a4a0a8c27b073a313209dcbef0d1627c44f740fd9e42128a07bc603188d025e5f7843917ca07043008aed0d16096c38c8d53070631d468e823711e603f407b4045812e193201cca651879002e5f1800b008a04ec35a86370072222c5f2805b026504ee4db8beb0e460d2c136855513460e1413740ab964e28940f74053878a081a022c6eb00730114005834b13c600e45f784390d76014c5f1806f865a2fbc21c868b04b6253a030ca7114b6293a023cf75008d00e6022800b02aa0d2c13680390e460e144d18800807304ec01c80450d76167c0de826d001605543e08a5d19ea05445d689d513a201bc63e82c70dd21b7417a89b91652204c5f184311a3a0e6454684a70d9612d403080371762095a037c0ab00de0af20aac13b0f8201145f1888d02aa2db467a4155808a002c0ab813b008a002c5f1888d0f820cb40de834b10d61aec67a815101ea27444f18a7f14e20b1c68e84a707ce23c465c88e316322e344638bfd173628d43a28af50a7a095a0a8c5230a2603d209dc00b008a1e440cd4111832e32ac2db4045807204ec02287c1037a002c08886b50a7a1a5455d863703fa0e9452e8bad17c60cb468e8947151a282423c413b95722fba09ac4290a462caa088c11117de00e455c4111822201145f5886b0f8223dc4338a5d19ea03d44e88a7f14e20b1c1f388f11972238c58c88c7171a2ff45cd8763104232243a68ac30ba228c2088cbe300161e440228beb11ee219c01c844b0dea0f5c1968beb04c21a340c68ccf011a1e0467582a6814b159c2af8982808f1f4c7be86d7008e0292060c021003e00645f180d51b0d01160058be50a421e4452c811117ca0d4c31b8bf10d6a148402d806d037a07f455d81350c9203041978045110d04d631b8be50a4205540fe4111837a1e445f283530f5200e45f2800b0a4229643c8805b06a601b446480af02221b7417a8be317de1a2c21c81bd0296053412d87f70e32221c304803717ee2b82088cbe302222f941308bb4822300e40058beb17ca148452c805b0f22232405a86dd0dea1ba45f1814d02960d4c0de886716d6059435386830baa04445b6847719ea11fc4698d2e82231a0c3538be50ece1564088839909761dd2098c41b0bad021e20a8d50801700e45f6800b0262021c09a8be317ca034c00580b3010e20ec5f68131167a00e413686bb0b3e150c5848c4317a22fbc07a85230e3e200c1f18550826b20ec13686bb0b3e35cc5e88bee81ff112c21c8d7317dd021e00581bd026200e4136834b0d762fb45f182f303ee223419683f90dd22e3c29e8c99033e34745f78d7317ca02cc1628d5b010e2f944468134810f04ec6008887024a148c04380ff038904c601c8bed02621bd40a88d7315722fba0a8cbe3001604c4188834b11e609b435d8be501660b1455d82c88277054416a82d70da504d6059834b08722db42298bef11ce169c0434131801600e435d853d0919049607a87c917fd021e2918d3b00aa29a2005cbed010e2fac00586f5167a219c1308925125a213c5f2400b810e1bac00580391571002e7b18f2d1cce2fac3898e05055a002c36f8bed17de35cc6c882b701ae113c0928f19099e1c243c38561010e33343c88fd714ba2f941a981bd04763e5c01c902f20063dd45f18d7f138a23cc1b78e7106da321c46f8f7d0f261e9413087a9031a0fe43748131037a130c25e824d026a10146088cda82633e3c5e28b2f07223f6c2a98f8b1ef23da449d8f371e421ed470c87b2824b1ff45f140f991162f92043c0391572021c5f5888b17ca0d4c41d80390d6a2fbc55d853d0f2203e41858be311e62c9c52e863912aa09ec54a8cdf16da19e207cc03919e5021e01c853d010e1bd41308bde8163))) (q (ReplayFast.packedGroup 6 0xcc5de807e823b2b1c5f640b983820d6c248407f80661bc40198bcd00122fac5f6807f17ca2a0c0258108812f14cc1f681a310b101fe019807f17da025c49581a7163e2e4c5f588670012272452e8bab06be324c0ba87ff035e1f244d386b91a1620740db409780fe00cc4958b1f01aa297454488cc80ff2fac019800917de01fc04b8be5009605c204bc3d515a901fe03f8bed17ca1f040048beb0096090203fc07f00662fbc22084f310c901fe01983db07ba2fbc5f5800910ce2e9444b406797d62ecc60c889c80ab2fac4338c0a80670024019805517ca255c4ee89e100ce025c03f8032812f2c7c1638c0f16161f342f9890d0ab209fc37f8d6311d6068435b80b910120d2c5f28a7918d2042467b8cb30581019e004805517ca255c4f089dd14f200cc5f68067163e0b1c58585f30ab21d8408e809680cf0154033803280ff1bcc604406780122f9468f8bef168e153c03f405580660024033891706b62fb453a852f0cf62fbc6078447121a06843518c6900aa200404b811d107e04fe42081b6823b17cc3e482b112be206a082c631103629543e18523023a1c9408240af8f821f0c4d84067869a00ce0048beb10ce06fc0a981bf0012016c01980af037e18dc004803300b606f43c8835302b623a4450813f103629940338afe815f18dc5f78853015e27246528cf50f9217ca0a9cbe51b3a181453c87c112ae347c3d188f7065a04244ee89e117de07cc0de804b058e206c3c883011a6a29943e7889b083a1fdc0d18180827f1f243e388d90be5019e532809b0d22280c6024033837e016c5f58009038218c402b80330b4213b40578b11103629943c8815b11d204fc57f855b07a611141bc4033837e18c40e0805b015e00cc0df84a50c2626dc29084390d6a21dc1d2842900cd02be58f8beb10ce0d7c0048bef10a62e4c49589c91b26214463d8cf514da29dc5078a1114261f245bd89290d260b1c40a88c7162a084c5654067815e12a2019c0090cf600cc2d0859480670024297867b037e07146078b1f130207740f58009037e18dc2978bef00b600cc4818131136e148416686b5074a0844033815283d72fbc19c809b0d221c0c0218439052107762978bef0cf629d43f48b41149e27743e48c210be503963578361096d00ce02080090a5e2fbc1bf80330376039419683de838b00242978bef037e07042a780571b1a1e441a9813f16be206c26e83d306f229946a441bf80122fb45f584230a5e2ae45f741058a4629d408241b7969a229413c419f845610740d183511441066e5f58b9d1165060668b853282ef016c5f5835b02ee2fac0d083ee82ef35945f5817703421adc31b81bb04e231520bbc80111d609ba0b8ca79021105963e48b4d030105165d58a38827f1bcc689410997ca1f041b4410784d2150459940f984ea0cf2032cbeb0d6e06844048b7702121e144008065020d02e631b81bd0d91025e5f689070e760e9c6194081922e2f92005c44114ad0026005853b001100e60b18038808b09fc3b0844904dd00e63e7827a8013011401c808117de002c04b8bed001218a44aa8be30d6a17ec35a8791160e2f941a983eb187e06fc054813e812f224c1ea8a2d118502066ab800a8013002c0048be309810026005800900722fbc5f588611aad011600586f28073002c4cb80451572002c314895500122fac5f1879103aa1804516832d0d6a10e42fd8039065a28b4300862912aa2ae40ea871d074a230c2fa85790afe15f404b403997da00e42188a2701f100e60408038812f2d4c405404580122f8c02280b9012e2fb40258b3d065a2fac012886708722e9c3458a9304b61e4400581d5109e2f9401c8af104f62bb441c84d0812f01140048beb17c61e44005802510ce10e454980b90a8e07540258601065a067c2768be70f2a1d5c1b88d0d10720ac435386b10c820d0c68e8465008627ec4724045808a002c3c88be3017219f413a827705da10e430084af17d6219c0ea84ef17ca286c17c88f317da002427f81eb02ee12aa022c00b0f222f8c05c867d04ea09dc17684390c0212bc5f5886709de2f9450d8bed05f200245ca8045012d037e47b85a88173002c37940898dee294c1ee843c8013002c00489d8810329f44778bef02ae29bc4a440778bfa1a6428087068013002c04086290012066c5f78beb02ca21cc3c881d501121f043e387c917ca2f8c1a988f301be02243e08be317ca0594004800b0f22066c040835311e61f243e380b917a61a7403b81a3058621ba03bc62917de122c571856f0ada01dc60940b98f222fbc2fe862912aa2f941a988f308521a2c35a8357187e30bc54a809501522e8426684e108d2193c2b780b881bf037c5e9869d148628f41418811028a0b0c0b8872d03461c3c29882e315c613fc02e828507f62c9c0f6873a81bf1e44314895517c62f941a988f317de10a406f868b0d6a0bb4192833108b60d5c617843704a607120a2cbe517da077443b40df97c62f94345845b152a133436a408980122fac44581650102002c314895503361e440ea8be506a6037c5f18089028a07dc5f28bef04022f4c0db8a65187a2a54630845b0cad08065f28a4b100907de0058600836f2f4c5f78429013613820a2cbe517da266c45585dd067502265f283530c522fbc37b843509e6323c6cb88650172275a040c165004a) (q (ReplayFast.packedGroup 6 0x1341a58be500b6148405985ec809b04cc030804d17d62f940ea83530f22002459382ab10e6277c41d8ab317c2369c58a802500c62cec4788177010501865f2819b0f220d4c0308be506a61e44479804d0012066c5f2805b06a614ec0c980de833b25544f7419b809a28b4099800917da0c5419a404d907603ac5f283530ab21bac3c88009009a2fb402d89bb0a4205240a385ed0936037a026c133107603ac55f8b270bbe2c4400489df17de17943758639066a1104026419397ca148424d85ec83032fbc27f8b7082ff1e442ce413395722fba026c53d17ca255435a84ab009a04ca0bdc3a90f5905de5258205149905ce04e871a82e333e45f240ab907a02aa0b1ca1d04f1056e2e38a4482a70fc411341458ba6067a09fc8e102e504c6373851c82571804551410795022fba07bc451073d01de3708076813f1b6407b403587b200d2044c879077d0056083853b0dee022400a809e824f0cb44a7410985e21f42051c6b70a7a33fc52983dd07b6170c05140f197ca0524026811e81cf294c1ed826502b5037e31b8bae814b2fac5d98466813f18043f3862e812f0e2405240878c8606e2040c12b161d01fe5f280d517de051c04a87a700e228fa032cbed150624cc5f588671766037a025cbef09e6252201cc60109e603041f581010eda1f9a019c033111a012c03f803917d600240a287cc809702040198bef0dea00e4004807f00962fac43387a311ee210c043803314f21f040848b9900c9021e3948aa117da2cf45418b13163a1ab2040cbe5010201fc01c8ccd17d9020603f8039154200240198bef00b6019428d80d509e62fac2768bb3163e33346698b0b121a070c42084e51286102c3d08d49033d019622084f317d613b44338aa11a1e2854444890d16761f342d0835f10822c441638b4d02f629b445d4039801200e40328087198e0202043c0090072331c01c809700662f9404f84f9010e24ac58f80650c6e25bc1d288be813f00cc004803912562c7c4e48a5d1512027a043c0390012331c01984e5006600e458f808712562974544408789a6002401c8beb17ca00cc03283d701aa160c043409f81aa24ac5c9809f01aa187204fc63f0672027a072c3870c6e2b5c0cb8938812f025c019888c812f00cc0048beb012e29e407280d509d2012c08440e597d6025c3e0832d11ee06f400487a300ca07cc53c8039139e00cc1e0804109ea18dc03f817f0c361fcc181804b09b6240c1dd4097806601941e08be501aa146c0988415012e1b6c3738be500b618dc1d286b5152a104c13d84170832065c65685cf0b65025e01980d5078213d41eb8b9f08aa344a032c033111a01fc01c800917d601945f6408784ca0a2c14a40658fb207945d58aad027d00e60c080650ab2039404388f703021f0400487a303e606f4196809714f218dc0198bef09e6240c01c808711ee06043e080090f4607cc0de832d00662fbc07340e58e462faa032c1810c6e00cc1eb807f17de11042798065010e23dc0c087c100121e8c0f981bd065a025c53c863700662fbc2798903007218dc1eb8bef088213cc06a851b01822bc46a880170736042c52f8129024e16dc238819d1a7d01965f5817500ca329458f8b0a80cb0d2c03240398212367402584e509b613a42058038812f00cc0a980e50ab2021c3e081810c6e00cc5f784f3001223dc3d1832d037a07cc48180970f8206f447b80090f4607cc196803301cd025e1208d9d009613a40b187cf01e2025a0a9c88d17d503c66b1827a81cf0d4c37a80f111423272072c07f00120394438813e81cb01fc04387c1001229e40c0863700660f5c5f7844109e603940738beb02ea2c7c09f8b0b03261e7c0e181530b99039e03f87c10012090458f819281cb01fc043800914f200cc0c083d717de13cc0bb832d163e04fc0c98891013a069a043c033030206a42ac808701ca2f9400b805b0c6e0f5c5f78171006606045f28087002e016c28d8cf106a6039a0b8c90302e103965f2805b0a36035431b8bef08820e6c205810b08121394094841f0842049c07285f515e61a943448cac810f06a45568aab162200cc0c08be501aa00242ac8081196a0f5c0bb886700b618dc5f7844109e606f448183470736021c42082c7169a0a043d0871b145e02746bb8c07180a06742fa86551939021e5f281bd006601fc0048867010e0d7c02d83d709e623c461d832d06a62cdc4c08b3f0dda228444d80b50346066c5fe8a5b053225a41c68043133e0f3a043c0c101aa0f5c020808703760cb41ef41a980662f940d4801700fe06041eb8bef00b6146c31b8b1f1616070c48181af02e3030427987f707d605c43b6826e835f2fbc22084f302162a020d4c00900fe00cc0c083d717ca05dc4338bef00b6035431b844109e606f4481813f05021f1c4f087a10e360d1c04e839b180e2d22043c637078204c404341a78f4623dc3e0810901aa2d720c0c181111a00ca0c0c18117d601fc3e0832d00121e8c47b886717da29d40198bef09e61bd43c8804b04821fcc5ae8bb50fa202740478275008600dc448826f027e00045568cfc830300cc4928be4827f2c7c557813f1615025e5f587a311ee219c541824116c206a469081630f9e09ec002875b012d05d62aa88ea82e306ec0ce8ad882b70fd41c940fd9e3203f20a9c35100c9028e22b80a280ff) (ReplayFast.packedGroup 6 0x14340054005805a2fbc005803100122fac4338bb300421f0453c88f70f4606d43aa81f300ae07045768631028a08dc0028beb00420024005805700622ecc4338aef03461c3a002c7270362001413d809502ba1f041968009179a012a02bcbeb004223dc00487c100161e8c0f980311766219c3aa81b514f22fbc019869f065a00e4011805717de00cc01080090d3e1f0453c803900460cb402f8095028e0304025405f80422fac0de80310012219c0058bb315de068c3fb8353045d015e39381b100ae02540ae879100c2044c279881a80af00c4004893d005a0cb40de806d0f4629e45d987f704f605144438189121a01040218b211b3e07c468089e10e21012e40d8791022500e62208b6e804300b40058be5006600e4300805700962fbc3458021004604041e4404b806600b4005803917de07043188601001200c45f58bb317ca016c077809f15da1a2c43383eb00961f243e387c516b2019400c808f00be07043008019011e13ec04a8529196227745a6815b0506063c0e6849303f6163c0508c0108c604dc066405f8282017c050844508ba04e2025c02d17ca002c01c8bcd17de002404f868b103629940258019011e033c21c806280cb00c40048beb1766219c016827b0fee000c01e8a9f02b6277448d80f110ae09f2031cbef012a18040e08be500b601e4270838300e2132c2638d2d030607ec600852906c217b2025c1c115da0cb44a3403980662fbc345802d17ca00c400481bd00721f1c0258063003a0e2463a406397ca0024019802d00622fbc345800b037a00e43e3804b07d61f14290813c80bf2d643e28beb17660bec0a08351016a01ac510838d1042059201cc1bd0072018c01c8009005a2fbc019800b103606f45f58be50d16016c0188bb310ce06241198789165226e441f8841169a292c291804b0f4205cc0a2805f116a10e4532846b160615bc39882210911018e5f784390012206c0168bef14ca1a2c1968d1d13dd012e3c48b29137221042e3804a80bf1d2442181a306a208ba01cc033005a2fbc3458441004600c45f2800917d6002c28d80d5037a00e43e487c716b2012c1f5813c80971e245948b13155e24340b180991af900e60198bef0882002c5f2851b00fe00b434580230fee012c01680310f122ca44dc8009107e21045a68bef0066002c34580310072171c0b1838d0b8a165a025c32d128d00e601687890c1206245f7844109ee03541eb84f30d16016c01880091766219c1408b4b0f4205cc35f8145147e0454235826f0c762a442b7819119b9008e5f783890101002e0048bef0046002c51180730071002e0188009004620cc5f687c1023a017459e8a7517de1a2c01c804b004600e42d386b717de1a2c0188009023a0174005876909ca09cc412880704dd012e5058b6f169a1e5c55b834b08b100e6018800917da2cf40324023806200245f6894514ea2cf439e811d00ba2fbc0198be50046277c2b882630c2e2e8c1f5811f06b6012a011cbe5004600c4004811d00722fbc019802d180618040e0862917462fb44a28a75167a1cf43c8832d01f2363437984310bee2df45b7806900bd00e60168bef006600e2011c03100122fb44a28a75167a1cf408e806300662fbc3458be5006200b4279844101aa06f419687671a3a16b4011406380c62fb433d8b3d156e29d442082c7169a171c1d68d9e80c7310c4dc895d16f9012e5f58867006200241a88066806314f45f78031005a012c004806313be27c431b806d0259018e02580630e462faa031c02d00662fbc5d1868b009600240188a790f82219c47b87a3065a06f43c8806316de206c3b38a6507da22d40dc8061128d018e1eb86f511a901860308bee809700b40368063006200244ef8bed1416012c018800913be2fb4505807317dd01b619681bd1a39012e5f7844100661a2c0318873001200c45f58ba911ee1e8c3aa804b116a06e4533406395722fba030c09500fa0452011c063011e008a018c53d0f2201845f280310a422f940a4813c80631e445f780310012277c041850109f617945a084cd0f921f1c5368a7705860024018803310e62fbc5f2806100b618dc5d181bd1aa2051c552806d0f4e2fac1a48361016a0ad45d48afd1152079c2dc8b7f118e0a34596408380c22f945f78033011e1a2c0318082811f007c1b1408380b618dc4818a6680c70e0461b81e103c61b543818649011e1644678402394ce008c6a84061805a00cc5f78ba300c2006400d812680c3002401889df17ca2fb453a8263005a00cc5f78ba30d16140c031890d1a922bfc1c081890b8a2ca409581bd065a16444e38841110e018401b86b280c7277c5f68a7504c62fbc5d1850312aa2bfa026c63717ca07f42908a950c9100e6601860103822e8c34586f10072088a018cab917dd00b601680310a761baa018c04d026600244ef89570062018c026813303aa00b45f7824f0f8221cc470883b11161e4437a8441101e2fac4e186410bf21aa41a7850b11d9018e0048133005a01344398bef17da069405b899680631bac016c02d0ab214ec41d80ea805b0134099800913be255c0998873009a222c5f587c110920d4403189a317de10fc135863703421e4401686c30df900b6016803117e60422031cbed00c604cc004804d17de277c505807280c701344458bea80c317ac161404d8336)))) (q (q (ReplayFast.packedGroup 6 0x17e426284830075001e4cc87ef06261ac41a8800f00ae279c48d8b750ee62b0c5bc8a5b060e17a45fe88c7000d015e00c8beb10da2e9c40f8b2700460aac004805501d210e44e08229118e210c3b1879d04f232bc0558c2d048e1f8a01cc01917d603a40288ab3164e2cd4155800900aa21b45d380eb1b3220f45ba8b79007200141d540398ee6296c37d88c70042210c3b1879d15ba09e42648ac3060e00e201fcb15162620f4379871d090600fc241877317d621b45d38ab314fa35ac6328a4b07fa250449a895913421d7c3eb8ac2807f1aac00286f3078618c45f780770a8e008c3458beb10da10e4004827504ee199c1b886470e4a014c02c80350e66223c2fc82e5007704ec0218bcb050e02141c6835112d618ac32240398bd2001a001c01900462fbc5f5886d174e10e400480390302221401d8057013a000c3f787cb11061ba436e8d99117a00fc48d8c911585017600c8bed167a2fac028886d174e2acc0048d5f14fa1af456883590f3a02240a1820e80a32ae45f7403f97de1a2c21c803b09fe0e2c028841b007e11cc123814500ea188c0af8bca801f24345f784390d16096c5f58009050a1e644588a190c562f640d18cc9045e225402c824704f62bcc007823f047a0e0c13789f503dd015e5f78439110a00ec27f847300a2106c23d84810811015647e8a7f0ad5006600c800900aa274c02b86f51861015e00c805504c2015c0708ce880af001452040558032002402a8a5d17590156130867880a70d5428f40198a7a2fbc21c82610d6a002435584f10dea1ba436e80190c6e0e9462881fd02b201545b48abd157e27c463289c1027635a4028805308120c9404d804e80ab2fbc35a82610f96006459384f10d561b74374863703fa05646288439001227cc6cc89f10956014402983430486168a029c5bf1152046c28784250a7100665f786b504c21aac37a84f100122fb453e8a6b00a62da400c405397de098435586b50f962fb436e86e900a605640758bef04c21aac37a80090d6a13c453e883d106e120c5ed89f107fd014e5f782610d561ad43e586f509e200242fa83a7164e29f45358bef08722c2c6cc835913e22d0c083401980320b0a026c57d0b7e2f2a025c0d308f900e613b827500a500ce2a488a71b1d00c64858a98805b2fac3e289c1178e2084510402383aa075c4dc401581ea1eec00a402191ea23f45fe40198f7e292a00ac3590e95002e5938cb8801300145f288a6800b00240028cc7001600140048019002a008400a80091b2a0012010cbed0382048457685a717ca016c1ad89c914ba041200ac00b0032002400a8bcd023a01741e64019801600cc00480150a8a2f9400289c917d6219c00c8021038218043c4802317da18c402d8a1f1b2633d45888c210a461f145ac8c25031e00b41f5813c805b042c3b8884d09c5008e00c80091b2a0012010c0091766272409080e917da0bbc08e832b14ea251462b81ab0e822ad448e88a313ee27e409f827c803300540048beb176600144338be50016272406a8601179a2fb408e8a75128a017445186f1092a136405285fe802b2f9400580050a7a00841ad80b9002a00640028d95001100665f6805b0032029c0578170802b00545f2800b0042035437880a28043002c0028009139200845168cf4804300140048beb1756002c29e8be5179a306c3788bed19261f245dd80e6802b002c002812117da002400a8a751392239a00acbe5001600540058c1b0c0200140908bed001214f45d58c930de212543e483db09be2eec1c94015802a2faa005c009000a331c00540198d6e037a005c01917ca002c0a3805b015205fa00cc00517da00246ca8da500170024002800b004214345f68b8f003100865f28009000a002c010805b00462fac5d98bab10ce272450f8d9319ea0b1c2918a6d14ee1f145ac8b1113722c246d388211646243446389cb00a9008e005802100122fac5d980051756219c5f28a1f058e26e45918b19004629b453b8a47118e0d4c47886ed171a1be45fe80b50e8a30545668acf1611008e002800917d62eac50f82c713722c645918bb317ca27245c887c9127e243459d8353000a29745f2851b01aa016c5f5886700121bb417d80b5029e079c45682eb0512231a010c009000a2fb45c78019943e0792005cbe50a7a00641ad81a10d6e002c31b81750392358c68380ad19e208c2005c009000a2fb45f2801914ea272429e8263001500660028009139214f45f28beb10ce00645f6805b0c6e00846c98cf50a461f14011814905f61e9c1a880b5142e03ec34b4023803200240108005139233d43e2804d17d9008600c8bed17d6219c29e8be501aa0d4c5f286370262146c02d84f717d61bb417d80b50292052c0a680e50d8a1a9459681e71802182445a85c90bcd00665f28353001200145f2852f037a0cb413080ec80172f941ad86a111e609ec0cc8955074e125c4868d4d0eed001629e802d17de002400580210f8229e401881c1179a00e4002881b003229942324005806200b40e0800b17de00cc5768009004229e43e080050d1600e40118d3904f500c6004802114f21f045f7868b007200c4025888d0009012e2588b2a806300cc0168bef001200c434580210f8229e401c80230096255c4f089dd058e26e459481bd0f1210c2025cbef0016036c0024021800a) (q (ReplayFast.packedGroup 6 0x6c5f1800306720e9401d806500722fa200ec53d1a0d006e5f1801b003a0ce44a78be880b32f8c5b285230a26016401e8d69076613343e2861d17dd01662898ba717c6000c1d28b650d8a016403280698a460ecc2668bef013610e4348846e80cb09845f183390b6200ec334816080b32d942c4403b84ce2f8c04685b10cba02ea01cc0350d8a2e9c5f181bd06720e9401c85b1022200dc40040398d8a2e9c5d4806300722f941d2827b007619bc40089b300b2330a01dc27b0b76054409480ff082100e64db8be30da226d440083e3007500d6032843917de19bc32f845308a2112c5d38be300060ca41308063074a2d6c5b286c50072189c0ed8a011a0e29746748cf518de00d43e487c707c60a0c0c28068807301943358451174e2f8c130806b02f220ec01c8bd680d72d8c0754069853a276a033c0bd01850196362826100ca1bcc2a7892280cb01945b180ea80cb01945d38be300060ca41308b6502f22fa431b806716ca019418a8ce917d205e45f1832904c211f46188be480cf2fbc0338be303fa2fbc5ea857b020d019e53289f101c63362032c83b16c6019437980ea80cb0984362853d1245018e031832917c5018e5f1800301262ea41d28b650d8a018c5d38be300ca114432389b717d101965f1800301262ea43628ce104c20a92031c0630ce6197c5c48b8b172e044c4b1849e80c73384130868d0541009601288c28007000c5f440618de60c6c36881da80bf29d452e805d9392295202bcbe501a6248202ac0d30f8a35c45f2405393a6313a028c261186901362a584510405011e226825f0115004600880f6800b00145f4404597d2065c04c848a807f2f940488be8807731440a84039936e2fa2019caad155d00160de800480632104585402d8ab22aa441a40218f2231ca007c327037a07fa005c3a50d6a16f2004c3271b45001e2a287dd122a048c300818d0d1a09840e583270a6d001611b83530161000e29e80050dea000c004800713a630c2003c0050006002462c8a5d175a19e2002c0050012000c65389d3075630c2001c00f0006037406c8bb080070014016800f0cb21b743748007000606f4447800b17de10e419681bd00422f2c04b855f006100b6007802d01b203745d8402d800a06f41b34007801e001c0018bed167a00cc01680dd01b22ec2019c55917de10e419681bd0de619645ab8d1d04b61e2463a827b0063159c4608a33176100b600281bd06cd008668e8bef0872188c30482390f12008444384ab18ea1cbc0218a65071a10ac4b6400f8006003c31b83a5005a1ad45f7832d037a347434580f90032191c1c18c74805b001401886f50c1a0d2c0164031800a18341a58bef001e0cb418c827504ee00c4016cbeb001e0e9431b8bef0d6a001c21c8003065a06f40048d1d0d162ae45d3801900de10a409d89ed13ce00b44f28b2a8033065c2e285bc801f001c5f7843900060cb40de800917da003c3e281571a3a2ae42b887890955003e5f6800717de0024002860d06a20d2c5f58b3d14fa241455c886d1871001e29e800f0dea1ad45f78439037a002400389b70c6e0e9462887010032196c01982fd0f8a191c5e7837b007100ce00780190cb6001c31b870118a21ad4159800518b2000c19681bd063a082c010cd1d188231d200cc00f18b21ad42b28bee800f00240078bed17de10e400180190cb6001c3e28157086600ea003c005037a223c00786dd0dd22fbc19680071a8a1eda003c003000a06f4196800f0de61ba436e86f50032196c4478c59063a001c68e8bef08722c7c343804d121a122c4aa819d041631d453281f9110d001e7eb80f909ae3cb40058f191d2600cc70288a71b1e0adc06b834b089e33bc6438f6502aa2fb438482f70f0e15841a880091ad63e5c80186b51fce2fbc21c84b30476232c2fa821f0b2e0e9c1c682cb1c32001c3668abf0b5e065419f8a6501fa3c842438f69008e3dd4010403b8d6a0cb40de8d1d01f21924465864680433de40104019801e316435a856517dd003e00281bd001e006433885570aaa0cca01cc62d151a04d413d401997de09844fe400f97de1ad4665400b97de10e419681bd09fa03141f4860b1795000e002800f04da312c1a5800300320024593802306261bd4005402181e6326c7fd83b70f1e29cc3d28fdb02f63fa4296400b804220dc005400f800600645f587051aae00645f580e90006002400786f50043002c41e8c8a801f0984002802101ba003a010c0051481003e52080d91451000e29e8002800f29f44e0804504f1000e0028bef000609b462586bb0032194c5598bf917de000c35d865304da194437a86dd0dd20064486800504da312c6af8bed17de10e43458ab30696002459380eb004620f441b84ad09061f8c3b9400380a22fbc02e800900322fac55980e9164e00fc00c8b2700a22fbc02e8023055600245f5805510da2e9c55980e90872243459a80030de61bd437486dd0cc6002c6cc883d16ea1dcc5bc8a5b118e00844218763016a1e743d18add15ee09e43a384c9048e25644b28ac3185a0c1c4ce400380322fac0748051156601745f78005164e243459e8003166a008c155800900aa1a2c4368ba7087200e438e8077160a001c5f7800500ee151c48680230d162fac4368439001209d413b866706e2191c392805304fe016401a8733111e) (ReplayFast.packedGroup 6 0x6f401c8045062a2974346853d003a09840038003004619242cb838d1512221c007803d04de09fc02c802f006d01665858aaf11b204bc67a403784662f8c19c8a4d16b200dc35a4049808a2f8c453831504c22f94023ca5d0ee600be5b6805680472f8c5948931004a1922010c02f17da14f402c8bef00ae2db40108a7d17ca11445f180230dd614f402c8bef00ca2fa45f68b3d1982171c13f826100b9008e030802317d100be5f6853d00b22fbc02b8b6d004229f45af85230f8a019c5f4853d00ae114422980490d6a1a345f1805d03b22a54017804704f617c44d7406797da14f402c8bef00ae2db40108a7d17c62f945af845308a2019c29187c5009212fc4868be912aa2a54017827b060223ca033cbe914c20052032c16f02da059c0d94045808a2f8c5f78261124d01465f18b2903e900ee29185211582293a01bc03717c5006e01a801a8007000c0284007800e000e0018be28013002401d40638012203202ec00903a10166004883480af002433c40558012355a029c009169d012e0048506809300245e0404180121d9a01ec37d0c9500de2fa8597018e040c6788946805f1ad455d402d86a223dc5f2851b01aa016c67d400f8fee003a004c261008a2f8c0048bef124d009601e81f480370074132826e801314f401b8be504c20c545f180d300121ad44e98ca30a46006c5f18be501a62c9c5f48353005a2a5431c8041005d006e01b8be504c20c545f180d300922fb400486b500be006c5f44009804a00245f44049806e2f9418a8049004a012a024c04917c600dc29e86b517d2013e5f280570d2a0faa024c03717ca0984346853d0d6a170c49880490bf62fa2024c31500922f8c01289b917d2075c00a404b97c62fa445340378096274c01b8c308097274c3e0831519e901260248be51b562fbc18a805280932fa439b8be2808f00d40cb8067162d01160018be280832f9406988f280472f8c1948b270dd629744dc8023107a20dc0978c8b01c62f941a9842e807709841d8880c805b20ec0bc80148043297452a40158652012a002cbe3002a001439b8be8800b2fa40168bed062a2f9400a800502d205ac6d58bef13a63192002c0150de62fb418a8be514fa2f8c130802117d600b4002887f11022f6c52040058de609840108beb000a36ac5f789d3170226f2010c32900422312016cd57002b098401d801516da274c33c4015862a2fb401d801514ca01140168b1f17c60154266877317ca011c0208be8808f2f8c5f68315163e01545f48be517c609841948a9508fa0d4c0e981d7039e27cc01188f318760f8c2ac890d0d6a0542022ca7500b90056016803b17c60c545f680550652011458f831517da29f407a87bb0f7e1a4c5898c5317d2243400a853d12a900565f1831517da015401f8c0d062a29f407a87bb0f7e1a4c62986b517d22c2c0eb8b1317c614f455d8a8f0fee0054423896113a217645bd404597ca2fa430a404197c60984194847d03ae29844f980231876156448686b5074616c201fc0430082254201dcbe300062fbc1308926805b2fb4016831517da00ec5f6803f15422c7c506403f862a2fb46b98be517d21ad41a98be300aa23cc19486ef007e20ec29e8d35008e01140cb891114c1011e35a8be9157609ea01fcbe30ffa2fa201dca5d163e0abc019812512f230ec01d8d2a805b00fc5f78261005a2c7c585403f97c6000c1948bef1b16026c18a8be904c2075c420883f11b200fc57d86b505e6013c2418ccb084e0c04023804906b9013e5058a4b0bca2f9408c8804808f2fbc21c809b0d2231d42368429071a1f945818979149d00fe5f7802d1a5500ee4208aab036500de5f183ab17d100d60018be2805f2554122401b837a2f8c0018329124e2fbc00d89d3006a2f8c001892717de06340de83290bf61564346842d005e00dc519888716521cac4e381df0416083418e831f08be23642728cf4806b00d4001892717de006c0de8329006e221c3fb8093054a01ec08b4035806a014c1d988c317ca148c0048ce711b21f1c3e4878905861caa01cc03d046e003a01ac1bd17c6000c19483b11a3a0634190803510b609bc46583a30b8a192454682a3125e142428a869b115100d65f18003124e2fbc0de8329008e10b43fb894f080a15742c081e912a900be42d85fa80571804230401d8d1a032200dc0e100a900165d3800517da2d8c5b28ba90d8a006c486801d15d62fe200ec90d003a18a45f4401d8a7a2f8c001832904c20d945ab8be903161a340c682a3151d006e5f1826117d206f400d801d17d206f45f18b670dea19a4180866b1416032c01f80691536054200ecbb517ca0c54505401b96ce000c194826107560c6423e8c6f0cb62f943b983e500a61f8c5f7809b1aba252a002c0050c6e2fa2002cba717c6000c01a833917520e945b286c5003600740028a9712c613343e28a5d17de026c21c8691180a2532002c6c5174e0e945f18003006a006c00e8b5b16c62d9401c853d17c600f419c802b000a00ec3e284e7021a013c0178409149629f448c403b97c600f419c8005021d00e65d380630d8a14f4683402b8672026c2078bef1a361cac6528d1d17d1001653284d30ee600145f2401d97c60ce42d8818700761974338829f100200ac05f802703fd006e01a8063174e1b1400d801d174e00d4362806300b2))) (q (ReplayFast.packedGroup 4 0x297435a868d17c614f40068041175a2f92001c003001e0022001c04500160014003853d074a1ad431b801914ba2f8c2038d7300be26ac5f2849d055e000c46b8b270dd60e343718969136e17ec008804304de2cc41f580d1042e30aa009c045175a0102007c04514ba1ad4346853d001e2eb4020400f804e00a4002853d074a1ad431b8019001601145f18153001e000c02887fe801f2f8c002853d0d6a1bac2fd804e8017098402b8453000a01345f18be90762281a002c0050016000c5f4400d84c200240e98014800b0984002800d0026018a005c2610041001e52e803a800309940018035003a2c7c00081c100561b940e38725007e21145f74001808a005c0018035163e007431b82650672007c011805307ae242c63c8beb003600041d08aa70b16161c2be8025001e2a84666803110fa001c13d81970015008e00180451256063458f8637067200cc01f87fb0ae61c045508cd3105e2b7c650401f8ffa000c022892b163e012c52e867f12de06b4019895114aa33d44be87c70f92303c0be834515be085412587590d1e2d1200bc8a7062a09840238be4800f31e401a818d0672007c04982a305361984173800719c1003e01a818d0b32021c3308d26800f014c5f58bed07ae00b400d8843002e22e2001c04917c600d419c818d0762) (q (ReplayFast.packedGroup 1 0x14346853d0006016c0098be48007011400280070c6e29741d2868d17c614f4001840900162db452a8001132212fa005c53d0d1a1ad40204009808a) (ReplayFast.packedGroup 0 0xc5402a8be9000a1a345f1853d0012000c41d8000800700240228a5d0d6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080024000000400010000000000800a0008000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080024000000400010000000000800a0008000000820200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080024000000400010000000000800a0008000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 87, 101, 103, 115, 156, 174, 202, 205, 219, 235, 250] 0x4000800080024000000400010000000000800a0008000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
