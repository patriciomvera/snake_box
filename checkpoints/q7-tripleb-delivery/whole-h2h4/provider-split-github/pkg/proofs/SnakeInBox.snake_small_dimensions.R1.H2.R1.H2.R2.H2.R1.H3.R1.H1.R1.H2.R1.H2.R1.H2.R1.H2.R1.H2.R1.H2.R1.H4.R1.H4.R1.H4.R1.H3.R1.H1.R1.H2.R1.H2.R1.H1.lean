import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22a453889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19623445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622bc54831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4781f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xbbd702de)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2d452835) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844e891) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xcad8e240)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c48851)) (.fork (leaf 0xea1942a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13e2744d81b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e2444788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc357f2fc)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x2022043c841) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13a2544681d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722d41c835)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x10416f) (leaf 0xd259d338)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x102145) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5602c)) (.fork (leaf 0x1622b448831) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1d239c63867)) (.fork (leaf 0x17a2844e895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f636c6585b)) (.fork (leaf 0x16626c49883) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2cc53837) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3b472865)) (.fork (leaf 0x17627c4d88b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec59893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc758723e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb6d66234)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xba16c2684b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0xd5da4346)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ae34c63897)) (.fork (leaf 0x1962ac45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f63b4758cb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128649276))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xbdd742e6)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1a233c668cb)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722dc59897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15629c51883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x121892)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 3 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3a472865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de39c578a7)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23646b859)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11f80e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544a855)) (.fork (leaf 0x18622c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xee1d439853) (leaf 0xd45a1246)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21d432855) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2b45582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846c8d1)) (.fork (leaf 0x13e2744d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x79072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be27c4781f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11e80c)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2022043f861) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb0d5a2b2)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2644a893) (leaf 0x106605262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e29c4b837) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x140850))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd0d9a244)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e43b875) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4d81b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2ec5683d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646a899)) (.fork (leaf 0x16224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844f891) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x120810)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd7da8248)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439865) (leaf 0x12589a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1722a452889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be35c698c7)) (.fork (leaf 0x19623c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc48831) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17e2844f81f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c698c3)) (.fork (leaf 0x102a03) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1de39c678c7)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be36c6589b)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3945686d)) (.fork (leaf 0x14e29451883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xcbd9031e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3a472865)) (.fork (leaf 0x1b62744d893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xc4581300)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235462855)) (.fork (leaf 0x12622c41803) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2744681d) (leaf 0x139842))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11a804)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123816)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc2a835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b45588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d83b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6704e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e25c4781f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043f87d) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x122814)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ca31452865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646a899)) (.fork (leaf 0x12223c46889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x19222424809)) (.fork (leaf 0x1722d459835) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844f899) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb7d68236)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133836))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x124818)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22e454889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1722644a889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x1822c456891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11d88a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2c45782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1de3ac678cb)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b634c6585b)) (.fork (leaf 0x16625449883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722dc59837) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23bc678af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xcdd94242)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xee1cc33837) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239452865)) (.fork (leaf 0x17627c4d893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45d89d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc59893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4e891) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xc658523e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3746a855)) (.fork (leaf 0x18624c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb5d64234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0xd55a3246)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4e89b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214426849) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043e879) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2744a893) (leaf 0x107607262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd1d9c244)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822f45689d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224446889) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844e899) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xc9d8c240)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x11e23445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1822c4578a9) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622a453889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd8daa248)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622a452889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a899) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e22c457891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2744d895) (leaf 0x118629450))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1be35c678c7)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f63746d85b)) (.fork (leaf 0x16228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xea1541a815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844e891) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xcb58f240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc39867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62b45588b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1762744d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a859)) (.fork (leaf 0x15e2444788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d459893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xc3d802fe)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3646a855)) (.fork (leaf 0x20220438841) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17a2744a81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744c895) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2b452825) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xd2d9e33a)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc32835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x103145) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0x110619430))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13c848))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e636c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1de2c45782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c53867)) (.fork (leaf 0x1422744a81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a626c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea39452865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e27c4780f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615429843) (leaf 0x15222414809)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4e821) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xc758730c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x1622bc568a9) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x11b806)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc5a839) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xd65a5348)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e634c59873)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422644a889) (leaf 0x134838))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ee35c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x1622b454831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63b47586b)) (.fork (leaf 0x17e27c4d897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11d80a)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622bc5382f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1378be))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1da3ac668cb)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x12e25449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc738af)) (.fork (leaf 0x16629c51883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xcd593242)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239462865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4e899) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11f88e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba35462855)) (.fork (leaf 0x14624c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xb5563234)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xda19426845)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xd4da2246)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 1 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023846c8a1)) (.fork (leaf 0x13e2744d88b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5583b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11e88c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043f841) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x112a23)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb155b2b4)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xd159b244)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43b869) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10115f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2cc52835) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x120890)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1922a444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1622bc56831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23a472869)) (.fork (leaf 0x17e2844f897) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xb956b236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x20238440861)) (.fork (leaf 0x1722dc54839) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15229c52889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd85a9248)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d439855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19626c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4568a9) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xbd5732e4)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a26c4681d) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc598a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16629451883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x121812)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc33837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1762744d88b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4888f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc59893) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xc4d82302)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3646a855)) (.fork (leaf 0x14622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb4561234)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x20230440841)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x123896)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62bc568ab) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846f8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x6a054)) (.fork (leaf 0x16e2d459893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1f63ac658ab)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc157b2f4)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba354698c5)) (.fork (leaf 0x2022043f879) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de39c63867)) (.fork (leaf 0x1422744681d) (leaf 0x138840))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13a2644a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1941a825)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x122894)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x106a0b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235464859)) (.fork (leaf 0x14224447889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2d459835) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xc8589310)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622bc56891) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4d897) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb8569236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xba16c2a853)) (.fork (leaf 0x1822e45b899) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x124898)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2ec5983b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1e22c456891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbf57723a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2c45788f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744a88d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1f63ac6d8cb)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f636c6985b)) (.fork (leaf 0x16625c49883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea15422815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xce595242)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1121d1)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646b899)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844f89d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc6d8623e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3544a855)) (.fork (leaf 0x18628c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb6565234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e2644b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x102159) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141852))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xd5da4246)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d42a835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762cc5583b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xc357f23c)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2022043c861) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e29c4782f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd1d9c336)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43b839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744d895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2d45689d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea15429845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844e899) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xca58d240)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c69897)) (.fork (leaf 0x13623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c4578a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2844f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xba56d236)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc4c839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1722a453889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd95ab248)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10be11d8235041d103e44681e11125102e5498a4f0db9102611186a10baa1732202ca93021605e2200c1b503550fd62f9866487e3088c2ea861d0b990fbe3cd888c87db22545a38892879318441e443eb9026204410b43e9952a1f444e8880287c70ac4156888d07c3292c54c43df885a0fe21edc43114b22a4a1e9c31906060f3e15b82b9041d0f262f985cc878f19bc594866887832a4c0bc8adb02e90ec615782ab041d0e9e12082cc874b0ad4159820e87370a241478212871f3cc47a0429d853a35c21c5c29d1add0e2614e8d6c87030a746b5437d853a35a211fc23f19150dee11f8c8886ef08fc6434375847e32121b9c23f1905097612e8c7c86e3097463d436d84ba31e21a4c25d18ed0d1e12e8c7484c7098c630434584c6317a1a1c26318b90d061318c5a867f098c62c433d8016314219ac28717fd0cce1438bfc86570a1c5fd4327850e2fe218fc0d317b9099e1338bcc863b099c5e5427984f22efa14ac2791779096e5d7829504b62e8218dc29517390be652582f18f3a2572166c31306050b163378b110cd90b0e2f6866c858316e42dd8aa4857b1e044b6893c854b1e044b687b4854336143cf8d86853b35940008d66805709a4015827084fb2a443208b090c7d09965ea8bd700eb01d454b426398aa088c62b425d98e217e4639424f991a323c123c619152108fe63f8227190103666218c4115a6306206ac0d91859002e0058c3d185a08c4005825f050e30f406a8bef17fe3044005828701a630f406a8c3f184a309c60c8c0d17fa0a745f6423198062b4460240d5985a2f945638be680170a8406a82871802097c5f9827d17c6099c5e98247047e093c12e82630462002c79f8f3d16c5002e0058b70846308c45bf426384c62e2212ec25d172d093e1278ba6847f08fc5db424784ca2f1206ac28704be034c1338279182a305c6028bff17de2fc45f38bdf179a2efc152825b048e2e7c5d08b9b171e03545c642a5975e16245d542a1850e097c0698c291856306414d8c1117fe2fc414ecbdd17aa2b045eb429b9832300c5658c04852b0a545c5821f17190a561238b8e850f2fd41128bf684bf034c13e8be081a70a1c14a825f04b6091c5d88bb317562e7c5d08b9b171e034c5c6429584f22f02143c267179d09f613e827904ca2f0a13ec26717a109e65dc80031775099e5e382211791099611f825f176908fe127823f1749093e12e824f17290976131825d170d098e13182651e7a3cec5b0426580162dba131c23116f9097e11f825b174508fe127823f1725093e12e824f1709097612e825f1e763ce45af425f80162db212ec23116f5096e11f8247172108fe127823f1705093e127825b1e723cdc5ae425b80162daa127c23116f1091e11f8b81048e093c79a8f3316b1093e0058b66848f08c45ba423f847e091c79b8f3516b5091e0058b68847f2ddc118ca8d16e5002e5448b6480130024583800a845f0024582800a845b0024581800a84570024580800a8453002457d800a800f0024573800a800b001455a8006844f00145598006844b00145588006800700145578006800300045568002844700045558002844300045548002843f00045538002842f2a3c5458aa084272a345448a9e84232a2c5478a9c841f2a245468a9a840f298400541fb93d6002a0fbc91b001507d648c800a83e7245c00541f18f66001a0f7c7b1000d07b63d7800683d71eb400341e78f56001a0f2c7a9000d078e3d3800683c31e9400341df8f46001a0edc7a1000d07663b8800283af1dbc00141d58eda000a0e3c767001507163068006837f182c00341bd8c12001a0ddc607000d066e301800683271804003418b8bfe001a0c3c5fd000d06162e5800282e71724001416f8b8e000a0b5c5c50005059628a800682a7144c00341518a1e001a0a7c509000d05362838006828f141400341438a06001a0a0c4d3000504fe2678002826f133400141358996000a098c4c7000d047e2628006823b130c003411b8982001a08cc4bf000d043625e800681f312ec00340f78972001a07ac4b7000d03be244800281db121c00140eb890a000a072c4830005036e240800281ab11fc00140d388fa000a068c00708f60012067c00708f20012066c00708ee0012065c00708ea0012064c00708e60012063c00708e20012062c00308de0002061c00308da000205cc00308d6000205bc00308d20002055c00308ce0002051c00308ca000204ec00908c6002a04dc00908be002a04cc00908ba002a04bc00908ae002a04ac44d0011024e2208008812310fc004408f887a0022046c43b0011022e1a3800881130d04004408784620012042c22f000901fe115800480fb08a4002407b844e001203cc1f7000101de0fa800080c707c4000406183da000202fc11d0009017608d800480b70464002405981ee000202bc0f50001015604e800480a7026c002404d81320012025c0970009011e04a80048083024c002403f8122001201ec08f000900ee04680048073018c000402d80b60012015c059000900a602b8004804f0154002402580a60012011c02b000100860028025000d007e0028023000d00760028021000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2422942319386105c49c40a9868602a46258c410b66310a054c683065630b4118832b185a1a0c0548279183e301c19385ff04ca0c7414a863506362e6455c8b9a8463306460e823104f102a660180a918091ade0e581ae8d6b38ac2898e2c8cf732f433d8cbe86af0d5c10746b38012114a161c67305850aa61e382a90cee085a348c9d30d1f269c5a5899e8c6b18d45d6432b865630d2303c6071e091a2e3038f028d070cac61b426584ca2f622ffc5ff17d119fe4e389a68bf702f42fd467d82b62b5c0af466f9dbe275477046679bb20a446ed45fb84420abc2fd46619a161bcc68646599a96073c6a446479a32346c6858d0d19fe2b8c67b463d9bb220546ed46378dba2a4a1ebc3d713c62a522bbc271156e09b229fc9b70b89122e05d81ae87bf0c1c5788300867b276c1cb899e86670f7c54c430d861a0cc61948308863f2a4c27f840a85cb18743118210839f073c3b08a9285370cbc198829989fe1672143c5f70cc90a061728a9684c70a0454a425f8c6218cc108425d843e122a11fc62d0c4e084206ac5e31521034e6ec82991bb5002e31b863d047e09741338c6f04c60ccc18f800b01a6097c1438c511882314c601829b01aa3014621853f17ad03565ee8bf101aa3014621857717cd03565ff8bed17fa304c61280d518710c7e18f8c0d067a03646104333867a03641998c251876002c629463d849e326231bcc9b19550d161278c9684cf0d1431b832b1876099c1998c268c6f313c1958c35185a31346218ad518810cae1338c2318420a6c13cc25b1811099e12d831f181d096e19586370c7a099c13c863504b518f61328bda8c6f17fc5f54635975612cc5d4462f9aae001c6ac46199b2600146ca460d9b4209146d1460b9cca2444733460995223b544e28ed68c0f3c0420b8efe8c0b3c841178f22866b3ca40048f2a86670c7c60983350bfe097c5f7431f86661814132831e8c0b17fc5f6417182e22a4a301ca930bee1d4437246019532118c21d8a0c8bff2f942808be68bfb374c6f38de91bb2376c6e68af51b8510f654985f70ea210f22fdc06b00c9176e1aa820306fd175654c8a250d32284a2e7c4970c85172e2f6866a8b93207c55245c7952a200c40684a70b82085c40c8aa48b83205c2e045c5934e2d344d045c386262a5a2e0c81d042d16fe4db89a48b7b0c642c745bb8a36124424545b98bf2140436c81708b3f15fc2cdc5190a3608422ccc7b90b2726d44d2459187ea08422c7c7cb0fa20c0a2c5c669055204c410b42a98cca061c334429f85520a7c109417982f22a4a2c3c9a1166226a21fec3fd153116163aa859c8b072a645258a0c8b0318f45484417944e105c54c457f8b42051c2bec5ad042d15ee05d832f060915e605d83048aeb1ce4548407d80fa084a2b4c3b3076e2a8a2b3cac302b9159620d818102b50e5e3e487cf04210e561ca83970425158e1b48367041d158654a89110509157e413882b042d051e2d081470b3915761cd826a8ab3225c221888c8aa705f40bb455182e205d402e854d82fe084a2a4c5c10b862a922a2c96f12d625a44b682170b7a16fc55245439d6a25c475b4541936a1efc4d0453d82b22afc0ae453b8d1e1a34552443b90aa10ea294c7bd0421149628f88d68a2b19b4586866a8a2722cc4568216897b1d5425e451188420b4a287c45b141909fe13f8a948a1b330c66a450b9a16060c68644a38b5e16c42514509961e169a283ca4b109a1e6c282c897163222420b7c13702de0842281c79d13c21102275c89716362252234ca930eb613e4356846889d31e744f08966887f135c21f417392be2d144b1416b82e605aa273c61b09cb175c2e644e18be62572268c82309a1137e774822b1dd5136e39a87450351110e0a7844289a707240d344d18b622472240c79d1496120222cc73508b1133e48283ec899b284459e8a1489970c1457b8300898f37f470944c59ce608a473a44c393b626aa25dcf0b0975130657c83fe897f0d4c1fd44bd8e6a147453a862108d61ca224cca9507aa09fa24ac5430aa2126424a422d845a3c5225dc22d1e2512e64b58969154912de28f856c896b18442f984088947291451d8aa48943168c24ccb0d0b49123e5488735091d12562a185510b45123e310819a891b29b45228759150d066e548863d033618ea244c62114ea269a238ca4b08e1121e48a84b108c911a62348a92890b146426a4483952a0f54140444b8896118422c84548903116c446447f882a0ff223ec69b0b9911ee20a83fc88f3292c1f6840f02a2085a23bc6750cd911d630b89db134911ce33a867915490e6675a83991d6d11c63ce888c88df22bc552422d9e1e08b4788446d8bee2572235c6b10d5e0842234ca4d0bee1b7222dc84f08b5119e5348a86889b19e4339844d081e085a232c59d163a167a231c6ad0d560842230c7350a3a15aa22fc5250ad505060a082108897238c225445d8c2e26aa0b5c16b0c75116e426821088b31d140d444578cca2cb433344558ad62c742b4445182a6085a227ca910c762cb431c444d947a291c552444b91ee2a5c1568302888f22545ab888e888707c410b4441952a20145a48802887f2154356852509a910f654986a9149a1b7221dc853042110e654a828315da09fa141c283152910de1168442886b2a4439a862108632a4424e89bd0c75) (ReplayFast.packedGroup 6 0x44e08986c48faf09ac575826e89cb186c27241eb927e07ac49c47d18e5e1ed631087288f6706d405981ae8f6325b44b782168f5f105420b83fa8f5b18844db89aa86af0d541ab47ab83fe1b623d4ca97082a01ac169447f88fe2a623d3c2030db1044608886c486cb0d941b1820e8f1701cc169472b86b61c6620884028a7f188429f47138a5a0caa12ac25304aa083a386c1d712b9171e75c85c68e173a4c75543819d0a396c1c047099c623912383ce071c411c167038e1a8e07377c6fa47018542372237ccdb31b9118be6d98dce8c1b18bc30646f79a223492378cd111a5519066728cfa8c6b3394680437386e63352127c24f196d182e6508cb68c13328465846078c0a1cac75346058c0e181438c8e868c0f182c74a46058c0a0e043898e5c8c0b0df43868e4686fb0df43858e3286fb0df43848e1c86fb0df43838e0886fb0d243828df686930c743818de0863b0a843808dca85430a8418e834906fa35ea150c2a11b690c762ff831d0df234f22ffc4ef0dee349a277c4e70de2344a273c4d10c8233f2268c4d10c6a339a226c6750cee1132268c3730c12335a1b9c34706e633121a3c24f068e32ca127c33f049e328a114c8eb0452134219cc911067111f631282230be6176423e4485909e137411086a309f6121221fc22109de10fa222c2230d5e139a1b8ca5b0f150bbe22282ee832f11140cb425b84b60dc214ac25b18620a543028c48867f096c19f85ff1865137e26f86068e731ce4303474789be1d1a3d2c7390e8d1e8e7588ec48f433acc761478f9d623b0a3c3ce8d1d411e167468e9e8f0739441c5477f9c5238fa3bece271c7d1de67148e3c8eeb389c71e47739bfa38523b8cdff1c251dbe6ea8dea8edb375c6f5476b9bae37b23b4c3771b7d186630c8dbe853b34c414e47679a660a7237ecd330df91d966848d1c8ec3341c68e475d9a12347a1bdccdd19e1002e0058cce86e330c419f425b86e2096c6054371980e307a19acf1906690d1678b833486373c5c78e40a9815232e2005c0a9001632ea133c31b194902a63ae834506f60dc4054826718d91d7618d8ca88e970c6c65343359e360cd2116cf0d0459181e77e86068e8f3bec303468b9df21a2a3a0cef70d15137e76984de8e733b4426f45c99d9e172239bcecd0b91171e76585c68e673b242e3472b9d22182e38c8e828717398c1c543899cc20e22262ce5f098a182c73644c5898a39ea38cc7130e3239643058e688e33131473b47139c861c36717870b9c321c2670287079be61c166ee87039b8e1c061508db086ef36041bb46199b060dda1bacd7f06e90db66be836c8c1b35e41a442a186fa183430c8d770542362230cc6191b2d18363068da4853b351414e46fd9a8e0a721a0cd43068119666a08340864f34fc193462f9a760c721bec6f906fa18bc69c86591a9918be3178d5a8df3348c37bcd0f0de333e4320cce30c6b334c304ccc106e732bc1a3c24f193d0cfe6238294849f18141278373068e319c622833e849f093c6484605985e17fe6038c1a84cb2e6c132438f9732099219ac38f066a18147934335866a3cba1c7c38f0bfe181479245ff866a3cb226fc4df1dce182476e44df89be3bc22e4c5c91dca182476d45c989be3bba2e3c5c71dc6182476c45c789be3bb21c5c38b0c1639c21c5c4c51cfd0e261c4860b1cdd0e262628e7c87030e043058e6a8703131473c437786ee0e041508d90870318646cf43778c1a36b21bac37506ee0a846c743778c3236721bac60d1b550db61b68375054236321bac6191b350db63068da886930d241b682a11b150db630c8d98869318346d3429d853a0d2432c8d54869318bc6b1434187160d0432c8d52868318bc6b0432787120c9c32c8d50864f18bc6af431d87020c7432c8d4e863b18bc6ae431b86360ddc0548c6b06d90c6e1278c94852b0a541ba8349068231a214ac24f1925099619385ff04ca0c7414a831b0c6915462ec86a10b9907e63758a950dde1bc437685c70f26085c25388070b82172203ec00104e200ac03e81f88107154454940658442020c03240fb8446048c08880fa8b9719cc2e5422f845e298c53f45e38442019c03245cf952219dc2e740a18442028404180648b772a444db85e30c81154e05d81cb025a06ba2a4c21f0b75139611184e482172a4c08585528a8b25a44b585490a891bd60008201069e07e2233c2230242044c07d40098012119a281c50315291236004848c854b001415243c984460f22379c1a915ba06aa224c317045e0edc224416b82d62a4204fc225013d0ffe1ff8a9887f30fe454c46e58dca2a4a370c6e115251b8e3718a928dbf1b7c5494007800e1daa321c64315210b4e1698a968dcf00043b9422b845627c236ec80315291b6e11784488a2f089428b46d9800207e2264c00309911b464068a948d9f201454a46cd900e2a52362c22301f50b461688a9685ab0b5454b42d785ae2a5a16dc2db152d0b6616c8a968c1f089c30746c384420192017c21f005d08ce002823287cb08ac1f245cd844617320bac175152507a600381e882ef05dc549463f8c7e2a4231cc63915211b063208a908c7718ec54846bf845e29fa142c285152909ee13d8a948d77284454c46b994262a62341c009150d13565068a9888a7285454c43fb941e2a621a1c3fb15310cae11084d484f3))) (q (ReplayFast.packedGroup 6 0x100a42bca9301ea215c228440b952613f4356840a93e32114424821085670acc11ac1ff046a21ba4f7ca2511d1191e68d864719ea33fa4f6c7b112c512be25789eb8c2a124412e49e991c612742b6426d8c2a1522135c26d15d209aa4f3c94b1d35279657482d693c7140444641138246044a4ebc901111927564b28b2912bd273639a8a90938b09fc14183d70f3e25724ddc93b164625022aec2390ab9062e0c5866a93731e6c37349a393a61f0443d4991806a09aa4c5c9e105f110ee21d8a16930f292c50b498585ae0b6c03581ff041d076603882d6828303b40ec81409307370c54a8de31bca18f46d786f893030c5415888188a5f14bc401497f949a135221bc74f086d15f62d5857c92fb082c1da826892f7168458b85a480bf055c02f815a92b70814138495989621682084c0fd02121b124abca910bc226dc31d44bf9532104425f4953882621b245cc3b1106d207620a82d28cdf19bc40e47398cde1ce2303c8b91d02099441e838f0c0d1e0e45c878287033a0445c83808b8f19bc2e347338cde1cca302c38f1d0222e4132883d0c0a3aaa262c8b909891d2e1c7874a8c1b20f430642a1871e20f413282a11b9d0db641e836c89df0e3c13284ef1a550dd641e83748ed320f43b44267871e099a127c265071e093a054c38f01510c761c7883d04ca0c72380c265071e20f438044e7871e0994273434984ca0e3c41e83491be917fe1c782650bfd253e132838f09de34921b9c38f04ca0dca1a3c38f04ca0d1a19fc38f04ca0cfa06cc38f04ca0362268c38f04ca1344680437b80160dea3d2c66f0f49137e33784de8e8f19bc3a345c98cde172239bc66f0e6d1e1e74087868f0b3a043c2438991720e221c5c8b91ca60e2a4a6ce811d11252e7408e8a822b045436249498e6224524a3c121024a083a49bc11702ed18b628d862d04b924ae28d862d0fcd248e096812f041d247e2858d18923b26b44d98aa49237032c252857e92132a442e784970cee242248cc2170f621e4c4b049178d4a1a9c3a885f70e1a08443f180eb050d24563aa862b0e51190e548864312132c8c2c0490380661f5a37eca950962278436e46199a1606446864341851e00d41374335907a22e4740866f152633dc28586411a2a1bc469783410dfa0dd430c8dbb0ede37442638de70eea37ec3c18e0f0f0a388c3c78e390f4a39341168389066a3a2c25d8e9b0e823ab475f87368de729d437948fb847a090c10748f9952e01cc21082d091ef2a643548a4f09a923ce0da86f291e3310c2d98c4091df300c2908c0491db03542f0815e91d31ec449f48e7824e07240d648e18e7e18ea451ceb511463ada46fc1cb014a06aa46ec265071e0d1c33d850c91b729cc22948cb84d62326145828d154508661cd821905092316036817f02bd230e54a86671bcd22f6116874109760cd23ddc6df166a18da3dbc7b70f76084245dc0b3036a1bca45bc7b91349002e1c78c9b116e002a1c7cc6301aa3192132ca9104ca127c1c748b99cae0c9472a43359e3e0cd245bc267015113e629784f9065522d61e583ae808b02cc41b4031808a00c401748a39306260410b48a1930a25920f1c1e312c514ce297853304210fc610885f507e1227e0f381db112d22760f681df112d03d62d180f50b39226e54c8a4f0d7522562d785b11549222e10b84a70afd162e54a89db096208fc2c548878b5613cc2d148838062010c0174881879a0eba43ec73f093a11521c9ca49072521ee4de845c90f31e744b34877824e21d60e881a6845f26e41174873840621ba438ca9513b612c436e486f84361b62192c325152d16de27f846483c7078c4ae45b58b6e16d455242c58ce617ac16242938526084a436c42d080520ee0e4883a90d7291c1c948698ce6085a0a7c88d1072225c0a78216886f19d4334441d949e0e4627f888c84b70ef412d42958722106421b425b883a1b6a06cc25b01b20a52433cdb71b99208e4118a9482cb0594549486589f60842431c5ed12c606fc33648619d2e3aa237fc6ff042d20c6418863e90bf0c6c1a240f7850e17dc07b485d99c233a242dca930bd61b940de866c90b3053410b48578dc6062c31b439393ae00220b2c4f711260594371439187260e4242ac897029e2232429ca4f09fe0c7c0c586e2908717dc4e9828701ef03dc33648418b9a084241fce231c7120f66b9820d1ae920ee09381a6843b087436c4839952a1e4444b81ed0da120de18a8302823318ec08c86c0906b26c44dd8aa490670b944d0483196421602415c9d3050d20a674d88279d5a3afa411c79d13a21b4240fc281042520763d28737045a1d0418d84bb06890e461c88aa28ddf1bbc10b45178dde145a0e9c1d3154520661838af30605205e3088615042120566748cfe8a0712c4281445189fe224c20784510b452046486881090270004108481189fe12c42ce480d838a064c372480b8b4e2c642d048098b5613d42d148079532201620a8342900713ec195480187860eba3fec617152104762528669023a16823fdc1b3038206aa3fbca930bee13fc52a86368fe31cd43f547ed823e046c2b640b1815a02c4107420d841a2a5a3f5c6130e511fa627985ab0b511f9e249825c8fc718a431282108fbb2a9425c89bf12791b364e686790cd1187e0e481ae8b171b7436681df0b15186e30f861b0421) (q (ReplayFast.packedGroup 6 0x3ab25b1c0cf01961ec25b0c49f04d12d7e315869084e70c8c1394b5d8dee183224fc49f15212d6e105827084e700d41394b598a9a084c038815e96ab25b44dd41df83be07bc4ea4a0399c2142c6748a0296a707840f889d496a31e544ea8b4f83e214125a6c0d512752d2e19780a706091b9e10889f10dcd2d2654a83d5049a09ea5a3c8ef185a23c41a34b458a9a05e219fc8ef067d2bde6758cff15ed2d06258890d101d2cfe4e28dd0967b1efc3e28210967701d40ab4afd95fa0ff259cc69b0d3a084219fc8f1067d2cd627f88989663269c5a789a4965f274c4d24b2d839e1c5c0d34b298e8a1c3c4194b2388c611ac5818a92964318c42e6496192c22d1c4b1431186520c4418247f795261d6c3fb4317861e0c5a58fc417152615340ae429f9bb20a7c6ed4b1d864e34546944b1b80b205c258bc5f712cd012e169804b05b50c9e4a583268c1b252c3064659929619623b3c94b0ecd0a764a5829c863b252c18e470192961c021a4c94b06912c5650c88949627147c47188d69623105c2294b098a7618e2583c357076a0eba582c8d501820c0a2c7c2ad0626163a581c1c9034d20a605d852110211dc66db8dd30bfa1dac6fd87711c1e1dd47118a1b1c721e3c53d88290cdd17f66e985fc96032a6453b884709a92bee28e87310e51217668c86470cc2217257cc42102ad28c620b8a2502ad149e2558526895312a451848219bb220846ed4af78a163452408c75b10210a4e3ad85f70dd1034e6ec8ddb01a60a4a334c4a90cee19a257ac8690bc209f2578c17d02b92bbe0ae81590e8a01d42b54aed89f61672575ca7708d6261a143c4ab050d2ba63d8879512c9184605580b90c22175c2f88840944f02045134ae7952a0e6c2414ae5830205ec5514abb952a0a1455d82628d431a8435182108abf37642af8dda95c717d42e6439d93a60e744d34ae19532214426a4adf936e2a424a5cd370e8a34d2054c94b01521f9c65a40a98152332a3f3ccbd197e2b7c65645278a4e1f9a1ebc41705ad0d861b0811485b30f5c1e5896280ff13fc07a407b80f601fc16c4add95221cbc4ab452d8a5a14c41084ad9952a0144197827a95af11ac50b4ad591a20914181404184261534038803b8082013401d809e95a726a4597899e95a30c4c105802a955b08dc5564acd89620a1a565c7530a3a168a3daca750ea614743da4ac994ea097c3a98ac78a3a1ca2562c84d07dd2b064ed845c88df229c2374abf93a621a430b867095732a4433985dd0d812ade482891106092ad62fb89d312b925ee27f8ab50a8a12e447e897a956b1d342d785a6956701cc0ab4549816e1522558c397095d0c5e18b8aa2955f06d405981a8955b0c4c18442878eb60a1a1afc35f06c22522555cebb0b912aa648685b6954f0574561815e90ef02ec43b454985ca1522550c4910ae52a7e685818d1a192a7654b82d915860b6a36dc41f0db52a6e3e987d508c52a3e4e9845c906706a456681ac8ecb26dc419475d8eca1d746858d0d1a0633dc5718cf494fb289449c4a538faa2682465c1b5035d1e1e0808466823f047c07c85a48f0b15a446547838f061e1a1c5c38b0f0d0db61c58784864f0c9c1b6494b815233323c3c94b0f0d0dde4a58e9c86eb0dd441e83771b81290e1ba8dbc938b0dd46dd43899c9e0e224a4c0bd14a51d163a28a908aeb186c2ba8728925710e44e2491b8192290a485c0b701461f54509487b93a621ea46dc51d129121ce0da80b3024e187a124c249055621ca3c5ca9708421e2a004c9d9001121ae46d8a9890a7032448d471390a62a4a1dfc3b5077e2a4431085c48497092c53e43f18f8a24aa1b1c0c507e10ace1b182b284db12ac136452f909214ba089c361022513b6485886a84b70c8412d44d98d3a13b426c87129517105c4fb83fc8f13083454587888c171d2c30547bb8f762a4a546c42d15252a263ea87d304212a1e5258452877b0ef41dd8aa2950b2a4424e89bd089d2a0e1af8361041d2a0654c8563068529fe05f830294fb0d7c4374a7b9c9a0e22332c4b10cc929b605f836494d70494530c04f005d297e0db81b115452976108823f0be21a542ec4a5b8f4e083a52cc719017e2062529c0bf041d292624e849f04d12916196830881af02cc06b4a438f62177c49d4a3b952212444ab45d98bb21732495c4ab125518b6255862c947325b43ca895e946f078c10b458b952a162c4384a3593a20be22c5c7970b1528c633b866a945f1e54421821694570fc4108472b86b20d6c10747198e321cac1ac820e94530cbc18543f1817202ac34a83f094371e0c3c2403d94362a5a01dc03b007a056a4a6c9d10f59131671a8055929a3924262404d809601540ad4041808201340ad4a27803e006454981cb010515c62b78b090ae121a633b88689443188439a8a210e51288e3a9872894431a9c3528210943738ac1758e2c920f37641538dda8547376c1518dd88f87376457a8dda8e131c241c045298f8614a2371c9070b390fa654a879d07d11b863718b270dc1285631389d3134d0bc64e882f09427274c11f899e942317844db8938941f2a4424e87450c7528360438212808f055c023815c94132a4c67a8661140733fc68a48e1952212744704255817a09520b0c42100e60582414c94b105117f62fe88c280131d8c004454d82fa15324ffc2ad082a) (ReplayFast.packedGroup 6 0x301e11b8a28980b03643044c039bce2dfa5dfce170e092e961568ba186262b3a23dc2ad08f52e3e20a807302b52bee3498afa971712c43ad8aa88f6b29543ce895c8f0f33846748635177d1d9e67084e716ba2df4306469b8e6a1ed22e8c69b0ba1184606286ab0c210d461a8878686eb1d9c1ba429d853a0dd23b4c7670ed10c6e14e8768845b08b418d477397161dca5c6cb8b1c212dfe5c58e0e815302a45c746599a5e19625b8ccc917192bde53a8b7095d7211c5754ad794ea2b5a558cba1153128265d28a9090bf217c54c491b81562ac2314cb7f1529149e31485268a93028c2a4439d819a246a1a7cadf073909261a7824889cb1a942fa84e481432bdc504406780ce02825cec75114aa2e72600c2ad062a20625ffc96f0bd2258236cc4130685085610a86d880cb01ac032494f8ea60d222dcc96112ca295c2dc460d929e18325fec23706322d2a5fdc73b0e5a12e2421c7510d261ca2341ca510d05180e3158a9314aa1d4442189170c052f4e68a86f095ef2f4c57b4bf99c2e387a5fbc755028d2fd606a81569297032c4a544ef855a0b32193c4ef064d2fce0e5848a97e31ec44b24bef88261cac1a14bed9202208a5ccca950f3a2e625f5c4ff14aa221c2d180f50f6225844b285ef0f2a15f25f4ce171c452f9e18a83b110312e764318b9c8aa317cc2a848ef8afa23bc2bf4be58eea388c50d8e3914f6209e7518e8f0a86209a337c78f0cdd2f8e286863497c308dc2bd4bdf855a2ab2292ca730f8224142924bd7952a0e5c5eb4bdd952a1f2c5eb4bdb947e24725ecc4fb09412f5e54a879d16fd2f561228a8906111eee5498a5509fe1d6c2fb87ba972337945c84bd3979e34525e8c115041d169e25285a6979f198467b4bcd936a2cc237bc6f70c19204e40989488f2725b43c989649233034406580cf12312f2e53c87cb133d2f261bb8eac978f127c2b54bc58e8a15ca5d0c72b16d91bde39986f68d2b1a545d048219b5e2a546e28667173d1d066ec8ddb10421d024bac97511292f0e2be84a0821b04342b54983846e2a523e1cb910f86260a5e0cdcd17692efe504850b1a292ef6696865897773ad44b88eb69773331c5c64bb78512256a5dacde317212ece16087b0976318242864233851208ca4d4c9a5166626a2587c50d19d51cce28686408d1713cc58744bb8e661a2c25d4baf9b7237322c8c23f0b212eb670f8b7b9bc62e447054a0999d633d45048cff16f52eae7058e971c3e13125d4cd29064d2e9e2868ceb19fd29064d9891d097229044b145ff8bfe183251bc863146d209e3c789e70cdf209c3374875817621d25d2c6730bba18fa5d1ca750f592e862fa85d88e0714b410884ad04b917462e885e916411ade05281b50d6d1c0638086670e05051e54a8147096224345764b9f8df21c0a5ceca55145e2ad234bc6950d2e08425cdc473078d2e661cb8b868d071d5c341402f896600ba040c08104252e5e08086c4972b072c05d81a697272c342e54b8181aa18ea5b8c46b12291ed635487b495732a4430b89b715712dbe52f81ae85530b0c10b84a505512ac60518ab09657070c0d881ac90b72a444b785dd12c2061c13e4859952219dc24b858082e72cac0b9410d821a15ba0dec1bd0cd5171e3ce8b8089bf07040d74147828e2a521c7c5c90b8e137c345838e8c07216c30181e310b218da555c90f0d0522f6404821682e7032c06781728d0b3afc7548aab1179058e0b186c48d03032406685df11d1058e0b1815c837b1a043428216831706f40c54b198eaa0d22587c0cf019a15f42d38b0f110d252e2be8853094a23be58c85a682e71ec44b281730f2617bc10b4147872e051a402ca99055a20122c5c99907f5051e54a84b1121a051c2c5485f8d32293435d483d8ae22a4213bc27706111dc638087028e83206c10b438f845a12ec42f43818e8212ea1becb6f16e21dc2132cb6f11de33444a58381107a09941c7837d1c890cd65b78b710669237666888ef11b919be5b8866e8c0f33444778b6f1296181a302cb6f19a223bc4a586048e072dbc38142a199a223bc4a582a089df23bc66884ee8ee72dbc3b944c796de131a127c8ef049d1c064778cd10e01139e4778cd109cd17fe4778cd10bfd253e4778cd1129d0dce4778cd106e50d1e477834681b323bc06c450d99a21432268ccd111de13421bdccd106f5002e668800b19ba33ca116cb71045912ee5b884ba97232dbc6fc4b8f99a2336a5c6ccd119b12e2e5b78dfa971329d435786b1072e097c4d545098a12168a5c3ca95121a12b436e4b858f3a2592567c303159e0c225c1c32f01760c02377c5ed12de2582376c6ed0ddd2e0652a8ab496ff24344384107820e1b12295ca790a561ca21a4c51d121a2024445431d99a22dbc477831d0e062dcc1a448bd96e21d1c45e4b7d8a1633d25bdcd1719c219025bcc9b70c422682378c6f1064d2dde56f89a096eb040457c4a0d936e2cc23e8c9b51341014e3a986930fa100b6029802d1419126e24d821696e7370c3e18dc496e33c1c52b8f0896df37bc54b82b11be1191e682864696172a6453a86b8832315bc5858572831b06440c68212923f2a4c67b8d03123d2db654c8411055a0d0a5b5c0b306320c0a5b4ca99055a12fa5b3c0cf01961e543d889d48aab16842aa825c95fb2a6457e83f884ef09dc1384b6593ce)))) (q (q (ReplayFast.packedGroup 6 0x127c0ec804b007e176c20f8213044a2a4c2a68211095608fc763824106260a341d380c1148a097461b8a5f131a264c0e08b5907822d140f480d516ce17e409d81bc8bb72a543e7862c8b0b2e040ac45318cce36bc06c874b0152002c285876119c233b46818d190ed23a3c76382411c820e9c05e80450182248c60c8e17049e31dc5018659138a1db42638775143609dc6e284af1ba23a8c6f3854316fe1e3c7118e3914f6279c7568ebf0e8e08b41c085c91d763aa474b80551c6a387c7058b431b6e2ea45488d21182e067c47644af86be22d213bc7cf095e2a4212ac4ab0a62161210dc84f10a2211c5ab8a9704163b1c1da824106260e9c05f80bd06ae086c7638241062602ac4be80db04ed086e22d8223041e09543cf84e104362a5431487b915a22a5c210804b00fa0e5408185da99331cd4548497d92fa3b1a13bcec704820e9c05f80bd06ae0c4c184820b076a0fc431686f5072e2a5413a82770f56248c1d7497d8c5a0fc424f897c992f211c7638241152e0c4c4288ace92b72a4439a8a490c75021e54b820512b6021c54e4c95952e082c3c54c939522211c763824110a22a5c1898acf0eb6324a440c12706be2202649cec7192622144448847152e21441d380c10b3a12ac308845a8d0b3a8c2a1868492af07fc16947a795221cfc4ab425584aa02f405f894906ae1e9a5c1c24d1705324e649845b0c222a42034ca97062a01a4169441b80e2056209dc13b04f9076654b841b05ce0762649cec71926091412686289927211c54b8851192e3b1c64989931929325e1898308992b09b45484c9399262134055859b15223254075875b05353256248862c99272a543e78b86992307fc1254b99952a27445cc4c8f952e105415682d2991b2b940ae4c8b936e2a42644ca910e6a184c4844c878bc228940f54b45968a2a4a642ca9911ef29dc42388f69907289435d4429885610a2640c5e1144a24fa5adc79f0fea09ea37ac3b516b5086e10d86f498ff29d448a41e183c207b436743c98bae0f2263ec417144a0d0a63dc5730ada01d419282d298f30484080811098ef2ee433d8a90976332b45488c9b0cf62ec2559c1b5082a2aca29dc41500bd06fe54884970c7e18ec3a1853a837706fc0dd827c912729cc1a144e193a613822b0c8930ac2224263ac8a911622a923bdc77b137113e635684f898e702cc6004b4193c22d02638c07505ad09961328e0298df1e7454a408385aa0b4c0428213003200fc0414c6d920a0fba635c74502b511a62a6846894fb178453e4bc785a609a403a8bc698d328944c3c847130d30362f98c0c85bb01c402682dc98cf274c5984a61841e10bc4f2c94714c10b5654b89e505a93196674891f1a0a217248cc9e11231318e54a89010f961e7436e4a0d848e2832180c52106011c0e4888905060d174e1cb870289a302ac2e940a1867e1d2c65a8bb919d61344050832698c312744e18644946f3a3c51b4c5f8f622ecc25385a08fc7139c3f1460d99ee1832278ca7510f50f96278832a852f0a5c1f246c3801a0e9403586c298bb19ec548417587e605d24bfca990d5225fa62dc31312f9316635484d498af2a6453988470b05149647188470a49315654c8a4b1601314e17289aa98a32524581422f8e76287c1174b7d855a2b8246fca4d09e61ba2286c1b511bd0c9e19f874b196a2ee4304850d0f0e3384273832716fa1bc2627c3db085a2a4c27f813c989b244419788088d6f248c35b45298a522c4a3f8c7550fe1160624e85808d670cb421586b28fff1e7c3ff827a989714d40294449883e1122624c57d0ae1311e2138176988b131c3ba4577851a15da621ca93084a06040ba4c3f86320f3c053413d81ea114209cc13d027130f6058830283a71cbc2f086c08387070c0e945618f3e1582338c8690ce130ee2eb811895b31e7c3ce8ad8987313fc5494c37919215a4138403b8a9a00ec109416982d20572563c735158d30d609383ae9867012413f4c17936e24e25d6c055175a38d2095c12b182d253653c894c885310942b444238852108c2b44c318bba25bc49e4c2f94f22a2446b4c2b89221182614c5dd0af9309e1968304807701b401d41c58326071436f4c2589f622324a6c7cb12992ece4b4896b1765308e25980510b3930863cf879d04c5307e549842d022e05c249bca93085a24da60ec60b0cf62ee260dc753053121060528840982b05f460a4c178246083a60ac1030a79210609381d11195001e0c180068bcf345432c45d38bce174c4204bc1912a168a3b3c5f512c51b9654c86a9149a2c2a31ecde70ee5078e5ae86610ecd053631e8dae81ef2a4c2fb80f70c6e1b940a681e28abf0c6456740d381a608942af4ba1844625225a1ca951b8a199c5e04593967a164a406c3b1174114ae3a8862b0a55078e4b181e3101a085a371c4b10dc51cc64498b43112114ae398852a979f24345f54503952a243428146fd952a1e7448686fc8fc71bc45e783268c4b1d5431287e30a5a2bb24a5c0c91295304e71a83889453252426940a7814e28a2608ca431ba1303e0a984a0981b1f8c4204be594960f6c23d4a37971a1dcc5f2443d8eaa2a4c21e85f701ee29342798a36970b17dc0f1434594962e12116c22d068924662fb87b482e705cc48c4c0b8dde24144b0894b10121ec257fc80515fe11ea604caff0685) (q (ReplayFast.packedGroup 6 0x16ac2d68531082e27d44fe886d0f62200c4b28a890f2a2ffc2be45318b5a16ac294c8e90f62292c2ee89bb113e085a1edc9b705fe14e454c8343082e02cc2b883f90b5616b41ed87b1137624fc44f8c28872329541c843d7938e128a09fc9d3027e0d7c4db8617166104fe4e980b3118204d429c85710b5a16ac05e80bf07ae234446388cd149614a44c6899d0ac613544f68185151204fc207885b0af914a64db8617166112be11386b48947287c58a44958bba09f21ebca99017a02fc4db856313a6185c59843c381d611aa1e0c39b05050e7624f863a85072a541418abd050905be4a482231511050e06a844e826f07fc4374135873a02ec03a82ff05ea14e409a838f119a234446387d50c2e26dc0b7896d12de04dc2be8142826f2a5c03a896d0f6221a41e18497121218fc20a813682df2a5c03a89bb127e08340ea82d302de1eba09bc74517e904d620b8137017601d446382ff119a0bd429c8343078227f4169820d071e26dc1e48c31151204d425085ad08f10f0624a82f500ea0bfc1c782f500ea105c17f82d3041a04dc29c88c701760e741a182d7010a1f541e0898d0fa6267448483d702de315a24ac61713a626dc5984469843a1106525889687af24f422787b10a9e050e0a184a08783105c03a8745092a28c402f804d0286035410980030f62263449e4137817a02fc46888cd0782158c1e1853905ea233417f88c711a202cc3e5839d07820bec05f80bd06ae158c4c68a9900ea105c1eb8a1f05a608340308c311292088c02b8a3102b21d142348a8513d204dc493857d139619e42204137953214a44f4813709461352234c085048a0e8c1cf8a89004a11a2163c20d058e2fd449c4441904a08aa1e1ca991496114a1e0c617136e319a1cec7cb152a234446088cd0a72137427184410faa12bc059873f017a02fc1ab85631532178451283c103aa24ec5aa839d0f6221a42be8497094a0f0a257ca89136e2852220c7d30faa2a5c17f82450422088c4a481ff10de087427084b514ae0fe21e1c7ed09910f062b18a990d420fea1c7ca9704161442012ca950032006c147855d004a09fa167cbdb12c90a5e3a28735035508a645288fd045109de53a88da84bb13840de89d307ea221443184a51179086e4e981e98be63034493896283cb1d5c27641c18afa31ea0b4ca91137a1274247403f8e8a239a01ec0cf027500b610682d2805710b44ff40299c5a00f440f4027804e088c64b88471d8e090454b831316ae21441d38309018225244888029192213840de89d311121bbc5e1402990a22d5c54b88471d8e090464b821b109a213c11f8027074e0304111894906260c2448880291d8e2b7c1cf87ab15221e7c2eb84e104fa324433b8673152a276c25886cf027607940f7893c805307fc5488a9513b612c401480c11d8e26dc2eb8a49005619cc2f2816917fd00ae09d86770c7d00a654a879108821b3c40d8270804f2134427823f04363a3c64b8c2d01b21d2c054800b108e3b1c1208a970626324c67b8a931c82380c5ab88510422087c255802707e20842013cdaf004e0e8456f839f07660edc1d383091522326c488867b183a33bc48f875d0ed202f402280c1183200fc478891b0922338450188dd152a3714504850b0cb219043338a45061a1dbc01489c50de22b9470b84c71ba236dc0168a91121219dc3a2802b0c7d00b63ba8de7168604ec50d8b7f1c162fa406781bd1c3e38e44518c911c6a29ec107805513ce045474b87a101aa3abc2278ebf0e8a1cd40164027804e21344278211047e086c4238ec704822a5c42883a7008a030401f8a90837b033c06589d315d105a6440866a827715f410b808b89ea169201fc9b70bc21cfc64384910c8a21a42d584e30ae5009e6d78c97109a213c10884ab043e086c7478c2d01b21d2c054800b108e3b1c1208a970626324c67b8a931c82380c5ab885119c2142c67687611a0634643b48027044e31745dd83a7017a0c2402280c1122230645488c9b11e227ac48d8c1d11ba266454a8dc5140619043338a45061a1dbc32c86f11c2e131c4e28db70bfa2d0c5bf8e0b17d2387c3bf8e3b143629ec4f387a1005238d402a8e971d5e3afc01f81a50eaa12bc5b3859e807f00b40ce84af0d0a3bcc2b189ff1002109452f402d8a1634844738cad0c0e181475e838e805703542b388ec805338b435a887f0b5a1282013c851108e2a5c1898ec70482021c426884f0422086c64b8c9319ee2a4c7018b57005608340ff802d007e07fc1068c2d1d8e09041898417082a0b3c163841f1de638ac04580190aba2a440148027137631045228531061a2b941e18971052d022e616854d11e214c201fcc931526087c4288847152e0c4c7638241010e325c255884d109e08fc10d8e8f185a33dc7208e03074e02f40228a4512920c3406089231832385c25788f104ee274c3778a91007e3bcc4fd856313fe305c400842501aa297c0b486c4807f03643a5824f18ee280c2858ce11d8e26dc24889eb133200fc2a18ea30cce37146d780d90e9602a46768d031a3219644e28dd11bce2dfc00587610ed21dbc2638e230efe286c3c780030d6a326c71c88dd14f619044f386f11d5a36dc3428b43175500fe2a68213008201c43a28584805b213c5eb402b952e0c4c7638241010e0844015827104d22a74109808b005a) (ReplayFast.packedGroup 6 0x2aaa011c0bd017e01f453a8a6714e22a641b2835903f6263c0118545152e0ab402c879512ca295c5458913152101662a289610b6216b42be85df030e24fc49e8a8b145a075452b889512ca08ac3ce87d90c5a1e241b8882e80470d640fd898f017a02fc53a8a9906ca1c7439280bb0046068c29b8a97055a0c4c18480591222018440485a317d616844a4850109f603ac1118b1b0422295c3cd896512961ec202cca97055a02f405f83650176008c0d18537061224442d18beb0b42140427d80eb00b205c40bc83e702920b4a02cc5f900b217644094359936e2a420fdc725165d008e01181a30a6e0ea405e80bb11b61c7453a8a9906ca29c45338245046e2a5448689d10f3a2f3c1f48823101226a454984a703f61ec41ac88a086d725c454c43598b7228fc5e0407d80fa0dac54c835906b62522202c17d08091ee663a8e2c85130a24147804086d702f403e80bf06d60d5c426884f04be29d456f89e48cdf1dfc50d866f13ce29ec71c8e2d10fe09521b5c35714ea1cac2c1871f0d5e1ac43dc8a95046e0dac1898a9686d729d439584d70b061c7c54b820b06d624c4499895a8faf274c37743c3958a0f0c2ce47b9872e21ba294c10315e10f0654a8237078101de03b8023041d13c64e389648833287451e86ba877f18ac4e9899e80fb01f411b83bf00fa091454a824114ea18ac43743bf80fa0bf435c438f938617844704269876a22d203eca9716da29d403e8a9504d21ee443d8a9086e7213c4014269952e082c03e8a9514ea14dc05d8313077e09a424f8419071e1abc3548373152600044a48c7917ed0e3e29b838e883314dc358838f94ea13c448a407d8c5609dc03e8537033e02fc0598a75152e0c4c278841900ea2dd41d8838e89e31cd45484419884228540c8876715261f5c144828f0a9a14a402043af876a0f541d742d1952210d434d80d51579060654b841905ce0b4203ec07d136e2a420bdc49f08c103fe124894880fb16b42788acb152e1a7c210820b15221a6c54987350c4229d40d2819f017e0c4c03e8421020203fc0238ac913d101f64a483b10002292c10e804b153a11ac248848f0c76144c06a850502ba211c0be818102f60c3452283bd00f92b2e548873514ea14dc48a4ac987361bd2278ca910e6a29d429b89150d621abc59e84f0957b04445494a8589222a4234ec26d1521041e34e8a8881ff03fc08348a5922213fc5654831841a082c4a043f994ae292c1fc47b794ae292c57e466b842e21a407c866a8d671e544528896878f129433b83c687a307341e886b289372a4424d88308bfb260454b43eb921a1e7442a888d07d613ec3db8b40815f02bc01985fc9343188453c89a0944713fc52a8c6c8a6b13fc48287530a6a168a50ac6a9144527d611b8c2693d7211c41649e98c2e27964e989a6934b27441cb89a493bb27443c949bb93b619a2418ca910c2e21a4418497d8d6a000c014497994ae293c26040f79526295407b453b80e614ea4b8ca2507f5255e1208c34927709045b5491b84120a0416849138bc223d64db81ea91bb2a4c2318a4f10ad22f620b886d055a2a5a10cc2190425130e3e584c2914727441a2489d94962232440c1cf039230e42ce486f93a2267a1f4c23707d120b652584d7166e135240fc05510372efc71b4801953230241fe42d598ea0b523ffc62b18cd1fb630b8c668c372a4430d863a87eb12c44f083f4891b277424647e384822b42246c91309191ebe1208c5a8ecf127c2b947579532116c2c146e1867e2ec220dc42108351b6646e8a908d731b6454c46858a3e2414250468384722d820f4c0ab03d119ce0548c9b04cd18b654a829110590b2611c8c36858f0b2416346298fc60c9a303c0ab1819181611b8c3e8ba71aa4564402b86ba00aa1b9c25f0ba502861b980a08bfb00444f245e597de2a6213bc69f04ed00fe39a803e8bb7028c5cc422f91ea08ba2d2c51d0fe111ee23d8a988b3f2bfc54c452b8d2614aa2c2c9df0d05159e3a98afa89832a6426083f887f72a6435c8b5707f5153e3708a92899b133454c4539848a2d6a298c9110ffd00a60148e2a89f3307454844d7950e2a62234c2411749112605b80c51532292c28744438c2e16fa1f2c9bd0c2e26921edc7b1042e1e544ea438989ae0f9217ac135152108060db844882df0e2471b8e030e0904fe4ab8a96826f316454c4135816623344608135027e14e42b885ad0b5608044e982ff05ea04d409f82010f962a5454b82ff119a0914403813709f205ba17ac7b1152e201c27c8a4d0ece2a22100c13f05fe0f6c2a783db1526233446088d1026a04fc4e987cb152a231c17f82450a720bd45258453082602cc43685710b5a14c463c894904020874234895d111a25940c984428a6316ac30b8b670a6215f22a7ca9908260d0a298cb930551066630b84730a29058e0cc81a102c50bd61ed8a931182234409f89d30f962a543e082ff05ea091429c80b3082e26dc63e85310c2e269a298ca97071e01c410583b50dea021c5688bc7073615343a28529820605721edc8cd118204d409f89d3118e14e44db83db0a6202cc2b885b10a9e185c2948a1f143227cc00484a308e6159c4bc889d0455159e2be85dd04f914a62b885ad0b5626dc294454f91a223342c145319526233446088c7026a04fc4e983db136e0bfc29c80b30ae2))) (q (q (ReplayFast.packedGroup 6 0x29d403b871f0c6218cc3ab4077833e008c03b806302ae01d44da817b02d22a6453a80b30a6e26ac41e8a4b00b2271c25183fb08a61c3c357845b0926115203bc17b02d22a6453a807706be2de4548407782f602f40b48a9914ea02cc0118537033e292c54b8063062605740ab807500ee29d438f870f0d5211542b7810d1526127c2d5817d0f62228c54a823705120ea413540778b0611241b98ae104be0ea41eb822300ee063464c8bc687af2a6453a8757150a32642b543a9873e2dda0bdc169153229d405980230a6e067c0bd8a4b00b2018c0ab807504360ea438784550ade043406d85ab08d6116c3d8879b09ae0f5c4b243a9953229d43ab80db08c22a4210dc169153229d452580ab01720314357821b07f505ee0b48a9914ea0d7c5af81a30046001c0b480f70706067c0318047152e091454c8a75062605ec488890d06120864158897f021505ee29b81a302d20e0c54c8a4b070e091453a817b12fe160c0b887170a020f0a10cca9507360f74619821882f705a454c817b15261a6c548417b952e0c4c0b48a99033e008c031815700ea05741af8a75016605f40c683a9152a0a24137817b152106360b48a99016601844a48223152230ac22d40f782d22a6453a8537108e24140c68a9102d22a6453a88c10a6e2de41af80f6831b235c3e987d508d6315a0b4c023152e2f9420a819f02d2008400d806302ba06342a68a930ea613fc2fb86de82d305a454b448f8eaa274c4a589ec887b27741a441698046067c20a82ad02d2011c02b894900c20c4c16e4169817a02fc1b28be5037a274c21e80bd017e0d940118be5055a10542b1819f0aaa25bc4b089650bde1e745498a95046e05a42474555817602cc29b857d0b0a02cc0118537033e15540c8807502ae018a2c2c585048a26a44db8a90891f0c4c102828904de2b7c24f848e8b0b15f42c28313073608141378a91093e1cd463d4585952a0d2438d871d15be17122aac7110e2a1a3a21ec2130a6e001c05d80bd017e0d942b1800313a6161421e80bb0a6e15543d845858e361c741ac89a68aab25bc4048349122224145ef8a94887b274c4b083f78eaa1bbc32f88ee87cf2a444db849f0ece066c0de857c80c7018c39a8a9080c714dc01180630176015c05e8077129201841f380bf06ca158c54b8be507ee2a5420a83b101aa067c3aa843d01aa10d221ec313155a2a4416e8c4d136e188431d8119093e09bc1cd8227037a085a1cec0d506260a24548826f136e0e721fbc9dd13a21e74178896503260d2438d871d15be17121f3ca9900ae252400080d507ce1c3c358837d08d50f9e29b8a9914ea1fc454843a98a7e2a421beca91136e124430d4063817629e429b890506fa2a644238057000e0bec4a4800100c6292c58087170e3e1abc358846b151230bc2aa84b3095a2d244e9899e86fb02fc05e8563152226dc3ff4359936e2a421a2c91d0cfd04fe54b8073082a04fa167ca7713661cec4728a1f0d7d05e654c86af18a903de3aa894b1532292c62a8905108e161440484d70f6227543cd879508d6085c25586ef1016272c25140078c56001c05f80bd06be0d9454c8a7513ca26dc548407995321ac462b400780fa274c377862b004633841bd8cad0ce633b43ae8537017e02f405980bb18320cfc3aa86e10e96252c65a86b518ee31943c3865906ea001c3918a7914ea299c53880f71c822a6477a850b0ac63b1c03c875513a61bbc05c8bf702f215f40de8be5152d05e627d894b13a61bbc2d1891102f22f9454b4179837a085c1c482bb155a2a5a03cc0791d8e142c4e986ef1d4618ac2a18e8f0b5615f42a28b9d037a258467b8be50be6190470085930de236bc5218e1706f901e640584b1152a01e46e28ce11d1e29545f28cf71c0219043788a431ba21dac46184c716fe1de450d882714f638e470b8e2280f306f410b8c4d17be2a5a003c0bb0a6e1d544a580bd017e274c377862b00b2001c05d85370eaa252c05e89d30c56088c2f983f5129201dc6058961152a01e43d88c4d0612170a003c007014613ec1a2870f0eae158c0bc85a1059d0d1606180a3017a02fc4e9862b0a6e2bdc54c8563134e26dc5484007817601640118ce106f632b43398ced0eba02cc60c833f0e9632d463b8c650dc21e1c32c83750a6e1d544a580bd017e01f44e986ef0c56067c0038bf700b2274c377875512961ad43158ce10ac63b1c19e8691133e269c6e28daf1512199c4e2876f1ba210f428583e7048a1bbc35a8755068a0fdc5258b67042e170c1d4434599c2142c1ac8db70de219041a28cf687cf245439683e706b236dc378864119ee2fac2fb88fd148110f64e98a930bee180a003ca99149610f40de88ef042e15f425588090eae116c10888fd0e1e114c000879b082e287c4a4896512ba015c25c8649000d16862d888fd0b450b3e3968bfb059d05e63ca82170afa05e41c44007800e05721f3c9d30dde292c54b81bd17be313410b43a9989a0c221a2c6d3122d008e01187230e3e0d144e989a7136e2a421acca950cce379c7208ef516860d621b8c941164a24f2167c2cf134d0d6670b8a36868b008c34f8a9906d20d9c4a441fb8bc219120c3c7551295008e0118a7911b5008e05f80bd0046158c54c8a2514962c2a011c02311b505e644488850b4505264868c5f068901665288759139e) (ReplayFast.packedGroup 6 0x14dc01381110e6a2a42088cc7f10090436426884f044604444e6845b01aa0df2013c00704ba2a5c013841502ae2a4c1378805149608d401280bb016607a403d807d034a14dc0cf87170e3e1c3c4fe843d152a05a44a48237149601640008ad704d607fc63d821d0afa16bc2d8850512da22ac0f3822e804f09bc54b800704ba201452580bb046a016401280b300fa07a40ab8a93034a14dc0cf8453021a160c20b8a19143e1c5c3878027152a08dc0b48949000211ac13581ff18f608742d58bb309e22252135c491152105a654a82370222035407e8a9105a226dc1ce816905120834102849f04d624f4020834f0f620124626827e84df2a5c003825d100a292c11a80bb017e07a40ab8a93034a14dc0cf82ad07620ac417e82f705e62df4229810d0222273438b84171432287c07e8a9105a2009c4db8a9502d20a2424f826f04d608141a78c330081097613b8007100a2a5a127c82d153108d654b800714ea2012012ca97000e201405d8537004a1c5c4a5402594ea14dc01241e982ae01ec003807d1d1e14dc11a80b3017607a429b80bb0eaa252c03d8007034a2a5c127800702ae2a4c29b80bb152e03dc12e807d0a6e055c5498007152e069417f807684bb2fdc05580c5097a2a42127c34911de085c54a84b3044a313411b8439049e04241cd424f80ee2a520f4c1e9037a295c52584c1152d07a63aa894b0d6a0d244778217152a371454b8755189a12ac4e986730016306419f874b185a23c41278c7719de1d7467b86e119d633fc48f862b064a26d44028a4b066a097405c80c50d5e07a456b433594ea116c4d587bf06b22cf2192c4ab13a6150c7518e410c5636bc3338bdf155a385c54c8ef3056229d413b8a4b09ae160c670846b1c060cd4192879b1d8e1c344ea898d0c92249c13e435988d60e2217fc0f70c5604544e682ff01aa31fc54889f913e626dc0b4849115ee1ddc3c68b4f12790bfe08a80d511ea2a4203bc0bf00ee252211ac07b000e14dc11a80bb05fe1d54482894b1012085c1fc81bc864b1eb454842cf908e212c403423581760c9438787170c56055c549807b000e01f40d28537129624144048217046a29e43158adf098508d654a82ff06b20ccc4ec8a970d5e1ac442382cf185e236411a8949022a035454885bb136e11cc50c81ea86b329e417a8adf13550c9653c85a5152109565138a9282af055c54b422f923a25020feca75153105ee07c86d082af02ec0fe822f152a01ec2be88a504aa05ec003897902ae29d45be8aac84ab15f429a422f80f602ec4a7421b89fe241420741fd92da1e54003897913a617dc4b3418d842e1bb427b86e882f7001c4024171922224145ef415782ae2a5a0b4c0d50c75055e3548007100905262f7896f12bd04e64248c24821b29d438f86310c66143a07bca99085a130203dc9cd157101de1d8823480c707f410a404791122752013c90d091a20240a489c9112a198c4054007817605a454c80071522274c5d14023952a243441140078a6e068c0038169004603dc54c8a75004e1abc3f88a90804f2a5c54c8a75070a0e1c5258383004e1c5c35486b1152605c40858177072e14040bf83c112220f0a013c75715c203ac2ed8aad1222306c0b8850104a900963f88a908047009476380f700ee39040118ce10166306419f874b015233b461688f1049e31dc632816915323bcc1bd875d000e01f47478537033e292c7018063004e36bc10d8769008e1aa43588a9319ee0e5c5018a951b8a19643338e170ede27142638dd11bce2dfc711877f1436209c53d8e391c5638b445688b3091e274c1fb404782d2009454c8a7504361d5c319835913a6269a013ca9914ea01644da822f11d61efc3e2846b07f61d5c50c8a310c6201d433f84a3154a1cb40c8402580fa05a407b835f00c626344c9899d07460e7c1228077064a02cc0118e8f0a6e067c3f0821b004a2a6453a87cf0f922e243ab4025952a2a6453a8a97176e385c720802712220c2401282b112fe2c7c26b4027804e1d4c5f54027953229d4701866719c20dec60c833f0e9602a4676875d185a23c41278c7718ca36bc3b48dc50ede131c52585431d463bcc5498cf7140619644e28dd11bce2dfc7118047004e19bc22d404789ae160c20b8a310e1e011c0ae807502fa0f9c2ae407781ee39040118ce10166306419f874b015233b461688f1049e31dc6328169153229d4779837b0eba01f47478077082e0fec35486af0d622a4c67b8a030cb20dd40868daf138a055c1cb8a951b8a199c3b78dd11bce1dcc03d835f1d46150c26b8a971c06009c0bd407b821a05a454c8a7500ee105c1fd86af0d62055c1cb8a950cce008c670837b0166306419f874b015233b43ae8c2d11e2093c63b8c650d522a4c67b8a030cb20dd46e2876f1b5e27146e88de70ee603dc7208ef300fa3a3c763818d02d22a6453a8077082e0fec35786b102ae0e5c54a82450d522a4c3878717000e008c0d281a30a6e067c08b83dd152e018c561841f0626057c0bf817d0736086448882f7065a0ca45728139000a01ec13184b3157215fa09cc54d009204e20c6cea30a86135c54b8e0302f7214422d831316fe2f5470b8e23122219ba0abc169153229d403b841707f61abc26b869d08b504360b48a9914ea01dc20b83fb0d621abc59e84d70a4e116a03bc1691532)) (q (ReplayFast.packedGroup 6 0x3464686848b0c4214743a98ac70d4a1a9c36586c90d8e0e5c19a8a21033e038c4f8826a8917036464d84f884ff03643a540a584fe036461680a5064a326c13343d3952e0ec428743cf8d3e1692092c409091618842b3812194f2038c06c8c9b09f1038e0598319185a0744465812502420f3c1e9830711f6038c2f1448b8c420c943a580d90266159c0d18a988813122c42084090e4e2042245c3250c261d2c06c8567034629d454c44098e5e184c28e884287eb184c1b8423b854a0c6c6908053067a171c22a8a96814b2a6405281b517e608ec09283cf00ce23ec4a683d2869f251c30f433d94ea14fa152cce100a617bc2ec833d04ee2a6434985a5054a09fa19ec50d185a036464d84f8866b12b42a442a58346036213fcc9b09f1068e53c80b306321c9c4ed8751185a12c45f0890d069e1fa419a85ad042e17ac0d1413394ea1cbc34982a50c42148c204833c80a72a5464d82670152002c099827f152a326c301813300a609dc54c427f99c233b43ae876918ca13e406c83f9185909765498cf70a160972029c237000e099c054805317fa30b41e980d909f217bc67787690c8e181467581b5176208ee090861e8267180c64d8267015214ac54a8c9b04ce02a402981b504762a543018c9b04ce02a400580530266180c3048a9082673384676875d0ed218340548ce119da31940da8a950266340c67a81cb07e904ce0548ce119da31940da8a951a32186454f839b15220c9402881d1046e0cbc245813304fd183647b8a9884772a4c67b85f10396142c3b48d191a0633b46778ce107ea08ea295cc2d01b213e42f78cef0ed2319448f852b19c118165498cf50cc209721fac48b0c0a04841fa460994f2312a301cc9b04ce02a4690831b0bde176427c80d90a1a30b22f8ccf71526002c28587608bdf002c677875c8bbf29d44bf45c399de340c42e423b953229cc4f540af894a2afa029c23b00a60c642e180d917c230b2029c51f047600345488c9b04ce02a402980a9001608ec006875d19de02bc192405386361da46908a79015e0c946778c65123e014c67045d999ea2a4c00587610eba19846708cec8b871d2c054800b001a326c27c8cef0eba1da432380af176233aa2e0ca97055a143a220c79d0881139e54489aa83c7139c0f14065855e01922ddc9e1095116e600986c28b0b17cc4c545818f9226e2222c5f30889053e0bd814e83c7078c306457f8bea120213cc9b10cfd0416219827880db007c00c81b50a9a01b433e40fd81fa04141b486c48af700dc31d4447888e2a622b7c4ff120a22320b0c1030a9a05822b5ce030e0e206a0bdc17b0db9120e54a824d090515765a187c3176915560398af88a6f214454c4535855a2a5a166c013001a0ec41664527882a0d742014511976a2e445b986f8814f0c640534337866e0f6413c450f952e0c8c64a411d90c6047410b44f194aa2cd2275c9690455139627f888e89932a5c0358510898708e409383ae8983293c25ec46309a912de122824d0df912be3348b270951124e3a2872f0355123e52b8a4b09810ea619780bb055a0c2a1a2c72d068a0ea2204c5f10811060e37d8183152511f6126857a88ef2a444db827c88c317045524455953210b423d444786ba03da21ecdc5152a199c3b7443988de1ec220fcc9b04ce13e419f8c1915221cd445d8324869f12c43ad834e87ff1294264434989620d221fcc319046e2d2a1fbc75b0fd10fd65488325995a19ec19243e798ca2ef21ebc7bf0ef503be4a38b0281b7036c077863e8787006400f8040877f1b8432043a98e5a1cec55242cb8c56057e4e989aa82bb2a4c00d817d168a016c0ae82cb02bd0e8e3cd86e6873f12bc014439d9522124432143878f7238aa1c1c79d13ad0ad654b82b50f510df63b5876d16e637421b9c79d16810dc64f08acc86b30cfc304434f89fe0d2648685a8866b2a543c881e10dba13ac15d85bc86671e044b68370864b32d45dc4321865e246454a42ff95320ab41fe42f386ba2752168c74f08ed056e039815b171e2c42167c851108e2e0a15bc42118290a963a887ea853315f425b426f836a06aa135c9010f2e2232134c23904d1097e33b84c884bb340c68c4235937a1602117c74f0ec62a920f4c75b053106964e989628347184c338419f93b619920b4c4e51521055e12f8b3d0fa105164c8854c822b0c8436d411193a62c5a083ca79077e236c23e8106821b26dc244407d81aa24f203dc497161101de4828755152a1bf437184b10f9a1f1c27d862507ea0842023c2cf152d009e3ca8b5303be0a92012cc0f099d001e0ab8a93000e06940d181e9004a009c54c8333085a24dc1ff8145022a0adc4a4402782ae2a4c012800714ea009c38f86310c66116c5258046804f29d43aa8111017614dc03e800700f6055c0128a970eaa009c54a81e9152606943878077022a0bfc08685ba82232b1c548410d8ca223ba013c07b0176009c38b83490f221abc3588397121a01f401281571526001c0d28537152e21c417f8076804f29d40ab8a93004a001c0138a4b008f135445e8a16804f2134427825f14ea1d545638a90804b2a5c0f48157152601ec00381a5017600944028a4b04de009c0868949047a011c178865b0879011e54a8805108e292c18987ab03fe2ab454e879f1222144c22384f50f62011a013ca97000e) (ReplayFast.packedGroup 6 0xabc264472f94ea160a21fc43f0421190627286408a7f14fc48f472d936e314a082c32d020917164a38874851f0b942e24273851e09ca004ca47001100b601680b311e51ca6106820b0bc2289460b47259532211c539824e8df7293c37d470f96ca3b1c387407f920a01fa391c9b70fd9183e122860e881b10341fe42c18582085a38fcec70e6d1c6e4228a228e2f1d343af8aa485bf0b7c1094131878a30d208dc11b02610b8e5448764846708cc16fc2df05c62a8a037ca9704160c8c03746598f3a196238acc9b01b11c3e3058ebf0e1e08b2388c90d10ca1202387c73705291bc61c0822c8db31e8c34e83991d451a4e74b86928dab370c54a876f029a15e21bbc3770f411ace1bb8eae8d3b279c3d0469393ce3aba344ce251c7519c6711877c8017002c3ae437b86f61d72334cef30f4918c6779874687033bcc1c0460b9dea1e9214acef50701025e04b829487470e8c1084161803605822f8cb330c6112f625e8a98815b004c05645d18be22a62291c60b153113e639f869c84d319a454b4251869609a2091c0c5024508f6155823c8063094401843cd84f2148a1b5c6710dbd09e619f84f8846b08d454841d386960f3437841c793a222da0c0c9d30c56269a034c4c70ef100b60c08a91136e188456e80370d121b6453c89a1046e294c59882790fa604d459c831914d62a444db862103a61cbc4698a790e52071c1b589cf118e233436a85e102322a5c15680690d26105c5168a330c322a9452b86b3005a2a242e88b21042e255442a46d986d62a5c63986888d272a5c54889b70bc21b6449c46899522060454a862113a216fc54b8a9506d602cc2c746878d6a1a1c344418190e60602331c6631529060654986930fed01be1cd88c900de0602386c90515d91bee27e888c8df3190c1cf4131826218e21f4c313055a13bc38183e886872a6415683428def04644f746f1876a255a261c7cb09862a52376c6ed11bd03ee1b480fa8dd3083450846e393a62e12370c62b13b6267a36fcdc3152a3044297455d9b7237342ae46dd829a1dc214fc021003e0a7a321c0c70192190a34fc01900360a7a297cc03029a17621b5ca990d3e0daa278ca750b8913ae4e389ad09d513665f68a9486df079c2784069952e2db42088ab106de01a2201c425080500b626c852f042e01d40168c308c37186c61e46c98f6204421a6c34d0d911b6e2888e0a86d729d41b5466f99ee19bc54941938f3a27444b2819305e11b6610686688daf001c27741af8392001c0d746d58d3e29dc63446d38c3224fa318c6310ead1b2615686c88d97380c60146c9882221b2363c017002a23ec40646c3976a171a0f9c79b03e62b1211ec23d0f55020e03880828d131a2435a4671982219c2174ce2b05d238b22eccdb70bb118a64e886288d7f220c109466f961e19ba357cb0f17c51a2634483868d4f21545f8422b954a20944d789c712e608aa2ecc5a50bb11a9636b86d512b91a762f08c608d232a5c105841105b50b4e54b820b08220b4a347c0071a4119fe3aa89588cfb0ab41898c068ce72a4c67b850b0ded19c63338c028cdf33fc2b5c50b163901562b580548cd301cc40e466393a2318a2b3cdb70acd0d0e2088342880b02e420243af86a60eba2fec5fd152d19863cc884d0cb324341c841f383e62242317cdb90c5d191e0e78753034d191606180c517ad11b6526846c81032a4c0408b448abf09042af46438e82199c54a40ad815a22e2320c33f064a3272073c0e704f5176e65685da8bb3300c2ec8b731b9918fe5a28501113918d612683d5186918b60e78755034d00c609780308c530e5c569433f867e2ee45b887e706b1189605d81d1034d186e11b82450df9186620b8a2507f9183e30b85be8c1b295c21689648857109421588c88c17214426b46098f022d5225eca4d0979181e2808a9303920f9a302cbe3163a1524301c50b0bbd17f618a878a8be3116c12745ef920a308a0e9c1d3152114ae295891e8a4f10b429345eb86b21cca2f1c1830c1d177e67a873281b303645dc8b710fce30122edc27f196a2dc41928c9d180904861bd8120824b002c295875d123e04922eccde916fd171e6f48b8c8b8737a43b9437d94860df22d2ca431ba515e64e2837c8acf27146e945619a2e19622a4cd17175114fe3398cee815302a4676452b815233ba005c0a90015148e36c86348a1f1b6432044f98db233aa19fc33f0c15139619f874a81b3036430544c189822a62268c91109c90ebe11c83ae8917246c54b40a1814218a2204c7310ac11016062860682471aac26840fd824603f2053c237014d0fd65438a98878700741e143e7880a2a4a1e7c8470bf90cd60e8888086370d344a942a58d562b8a05ac5df1531019605a80648273241409c405994e20162055c0ab0bb508ee2d980d683471ef4422877a82431d7409041338556248a092cbbd053904861f3829c81c7276c2cc40a5848215e2029ca910ce6014c00580e300a633840528ce100a60a9418d87691a420484152831b1a42014c11d887307e9048667a85c3081204940998a98814b2a4c2f8831b0ed2348412e8cef014a29d41e740e399da1d7418d87691a4231940718d21066a0974090874b03460362090c12106490cd653a8a9881c70974071869b153109ae3e7833481c7038c34d825c81c709740528cf51a06))))) (q (q (q (ReplayFast.packedGroup 6 0x18f43ba45c78b861dd2288c5110b8d1c062888e0c8b132ed470642c58e020b122c1c5890b05186e18c861a81ef03dc54c453d8a7a2bba0f2c1e51531058601081608ed329d443a473d87961cf226ac4d5153110362068a988a470ab429144c189822a42004c90f00111b1e00886c6824702e409146d586ea1b523b2c32f17bd150650c8a3d142d10d654c8a19147a114a0abc541086a055a3b1c397158115860028b4514961404207441988322a621b5ca99149e1a2c22d844c83f71cfc0fd408180320202119c20504650c3e11b830f0ac1038e1b585d91b8a038c6d7425192460942077c24901fe03ba3b0c0bd05991d7e428875f17420c0a3afc851160a1d72226ca990d32320a1f4c9111522185c3ad84ff149e1684626813d089a0fa221bc43715211d763ad885108b60c24255829a8a6312cc2984757895607a2345ca910e7e1a2a147c9b7051d097e252825e849707fc125404980922b9a33eca9704920d4433e475190a2211c1d3472f93b6185c30883970b7d07ee33b849703f51bb624b82988d17188c51d445f8e7e1274471845e89e71cbc54c43018eb613cc34584870601079e27981e68cc32e2c67b46538aa21372287cc19185a23c428744359522175c21a42cb936a0b2a0dbc1b70cc1092e155824a8c4f194c11a40ff86a203fa1c4c3890421097e2d6829104bd09e613c8cfe89db274c25a84ec8aa321341eb45178c4e15421c7c129071d101e7018706819f033c34c840683cf138c2d5851683b7079c0ed85048323138c0c841d183a2251c0d344f990d213e2203c5f70eb61bb21fec407084a0ff2201c40708051d3e290851d1075137654882e5071d117e26e845e871f0e3c54840f786ca03da383c707103d1a265fc86888e9b1e6c4ae46ff83061bfa3a5ca8b0f2a18323a3c88713d91d0648288088e7b274c37747339936338422b850f10ee30b21c4c46308b60e22151c2a3120e1ccc52f85288e67241c14f8732854b175c15246f98e8a1cd441946e1849a22d20e3c9bd038d00be24f802e8d6715f44bb86b28c53031431446dd929203ba366c1c9052d1ace4ba857c8d630ec4189830a8d0f040436242a58c3a0a9233ec20f09932a5c10584c889ab1ac442784d482cf059c553466195ca311c52f46058cc217d438843eb88b60faa27bcc9b183223c41e68a91163a2f4c690850f0d3633da0c7c1b109ed027e038818f05ce027a1a3cce119360cfc67483470c0902be2fb875b015d19ae0db825a8c0b338462e86048c671a7c37c45f18c6617c22f2ca99074a16e42f24603952633dc285845717a50ffe2d6867707fd002e054800a89930c4c264446d88da08420a3c745028d17ae05d832f0995163603289231729162e27a84a08b0716341f7859a8ac30ca4182455d8e8a2cea052c3c7014a2162236c79b08d913de0db88c889e3297c64644ed967a0f9226dc0bb0cf9130630b873d0cea08d2257c23f050d115e6568456877f30641df44a990d20ffa230cc19185a118212acc1919360d62040ca930396007400f825515b60202232c5e70c06158222bca91193619ec2f5441b8aba382a202c9db0c2e12ba14bc12f017e069a0f2c4631135077e54a85851496064c0ef851917ad067e0bf841a828f14a402040a5839e0a5a03bc0a50c56051c54a807713b602943158bcb152e079454c8ba5048a1bf20a3c51d0eaa2a540cf85f3028d0fee5c58a9280ef07940528a9707f6147454c800700ee1cda1fdc0a5152e079454c8469152a253454841e5814a2a5c54a84570c5629d427886e1135a079422b80a5080a2a5a0f2c7cf0f921d5428e84b108d629d440581e5000e128c2c783fa880b2a5453a86e10f921f3c23582450c5613c44ed8bcb174a0fec49784050ead0d2628e87550691115e22b8a9507262a421a4c4f50b560d22230c8f10639117674c86b288af029454b80070e6e029454a8a75152e001c1d3885113b62a444db845d0f9e1f242358582814b2a5405287cb0df910de35a868707d3177423b40a5952a10dc0528a99152e105417f859f14ae115c54a84b113ba276c3ce86fd0dde24341f484e1072e15f42908bd888af276c05d858f08862a4221bc0a5152e2a5421b84b10cc510de54c880506ce0da44a48736814b029454a8a910727276c3e58a7303c326dc22e418b936e185c4d340a59522029454a89db136e185c4d384430f921f3c54a890d0962292c3ce8711079217cc50286cf0b962a54220885503c219aa099c18b042d029654a8a97062609040528133121a1bf43e48a9104d6185c4ed83930a4212c452585cb0e2217cc254887912da04ea1c9ca91152a12c41208a9706261cdc1d38305059a0aac488892309b618b423284f509f6214454a84b11522276c30b8397133213b455c89bb086e115c3668217030a1e44570858b0d9e28f450f8460858b370c54a86dd063904ce5ca806502662b3a052ca9515262e2c5498a9704820c4c54a8469014a02ec5678911059a21441558923034e073c16289990f9e1f2426042c59526293c5488a9513b626dc30b8ac113760e4c41c82c514c6085c0a784f702ca1e5c3988463165222bc4538473073906462d58190887f184421f41df952a12c44ed858514961e744868bd70d9e2f640ef857c8e7702f405f8ab08e6f0904277473385461a7c52f804086370ab418d44c9952e) (q (ReplayFast.packedGroup 6 0x385c72086670a8613bc2888bdf17ca148475181bd122207ac2be80c71041068e64d84610b12041a0c8c49d0c2e274c03b87230bd60b0c277851117be2f9429080271222162c2be84a9042d041e3448a7b080e1bc2063cbd9032100f6063803c8047008c0838023034609dc54c41a3952e0ab401180070626206427782450df905ee4e9817a83231e74270839682f71bbc0de88ee829f1cac21783a514b5008e01187231521053652a890b1426161c1d1879b1242044207bcdc3152a2ebc0a64023804603dc548836306d503de07b8a97174a136c1228a9513a2110c54840f7952e053c11b802301ee2a6434c84ff14aa0c4c0bd891111fa243c18482b115c2217c20c8a6315220a4c23986170dd61af441a827c82f7008c07b8a99090a13fc52a8ac5152228ac1b1859b0ead053e01180f7152a24343ce89d101562a6434c8a550baa11345348a6308b61a542fa899710f207e40bd896912d61ec446f8717114e079a094cc130ee503de54b82ad0626090c0118129046e2ab440c8761122214840a789d30eb61eec07b8bea829f2a5c18982ad025220642908aad1222008c27f8a55090a2b140f484ab14b904a60118b8b152901ee3528bce804701ec0118a9108be068c26e402380462a6403d84ed1521008e54b807b02522a4418982ad05a601d443e87e10fca008c11b8303090a194a094ca9300f6138c0e489b5071e0ccc26981ad0a421d140c88a910c2e13e208dc3130e9501ee03d8723152101ee03d8a91153200243bb8a630871046654a845b072e151203dca970626138c54982ad0486053c11b88190ec201ec105872b0232087463c894882332a4c54b82ad0ef22a440a78313155a244411b8b0500f6082c208834d0f6e138c181876104861c64503842514c629a419683290e7e215428289d503e21acc63d8497149226dc10b83bd037604a4595407b9a4230642728a97029e136c4788c2d0e2a04946d7852b177a15e411b8761055a0c4c3bc8b05155a24443338a910e7e090c5498e4119ee3a3c2a189b70bc201ec07b8ea3193609e42b582a11b8a27443ce81c112de25b408c858b042d0466253811b0232265c40741c18c1a1b4a03dca910bc226dc2a18e8f1a4230642728a97029e136c4788c2d0e2a04946d7852b177a15e415683130ef22ab44888e170cce1cfc72084e319ee2a4c5258a6914c627dc503872919021a044b5896919362d1c13c8e03153a15ac2c285d914360704525879d08821564454807a838337144338b7b0d12387c53d869d03823a8c5b2876d08ca3aec43084c5070e1ad434684970c710706380895113c5053e5488779152e0ab4189824315262a544e8879d121a053c1a687b7032625940f18a9513a20d3415684110f3a1edc4b2819304160c4c486873f140e1a4436084410ab2148445684970381078e1a1873b06b62b54368817b03de085c31485010bc9053e54a89d1152236bc0a78c9b03c6091422141e39c2e370c6908c1909ca0cfc2958bbd167e04942bc85431d1e2a5c156831304862a4c7208cf7174a1d8461680f711e209e42b58ea310ce0a8434f8643073e171c50d81e314f620fc36f8e028c53223c4598690829f2a442f089b7152a24343ce89d10e7e1de452589f7140e1a0442a814f132e1bda14ac2951c050a3e314828e8ef31ddc54844e395221c8c271474b846e29222a2c193029d138e54b831315222a4c3bc84e30a8a0c0c12282370df913b624284ec8d832a541a68a070b1e24340c9814e8a8b1de45318a69152210e625a84850e7e185c4e98443136e17840fd8a250d821a2c33a86790422075428384391285138e54b83130c2e274c22189b70bc207ec12284e315320ab45d28309160a2444161858b0f62085c3a5893e89c726dc30b81fb0bc212d45348a6314fa32044f781d50a8a138c39f84850b362a8410847798eee2a42181ca99055a1cec181477793a6062a337c62f0529161626385d918ba19ba1f5ca4b0b0a0faa2c5c5ab0b151dd62428bd68ee713143784243848629fa36dc62f0db51c7e28f8c488de33a3c2a186f08b972f243d185430b951c4e2f084768837370c20d46d98e0a1c4a1ccc6930db219a4116839907011bc634e86930b9719a43b686f08b4f16b42d343998eda1c7c1cc8ea310c10b0e2e58b0d0585078e747854303c51c4e384845d0ed91c3e58c8d208e032a4c0e48c1e8ce32a444db861715e90a8659f88670d86380c0dbcb7b05421a240db460b952226dc24a4511885a27fc277876114d90536361814d0a2114be2c4814d0e010a562d2852f0542286c3c7860b045a0a543b68b6514f61a245bd814d0db512ee7018b7a83d71b0c2c4868914f62d943b685c314361e3c338822d09763aec2038860838b168c0f589fd141624fc0e28c4e83d71c4c42b857d13f607aa24aca9110d2125410b44658ce212ec11643d99d761722150ce170b85097e3578464836f286c0db41e38f1e1c3a0dbc78f0c1629ec1168b650eda0a5204dc0a103c636e41504099836e2a4a04bc09b0132025a067c0c7019d073624b825e820b0f640e68104815b003405646319d8218c238fcec10e3d172676085c88ee33afc318476d9d7e1c7a39cce991d511c2e74b870a8b4b36e42d244bb9d8e12ea305cec70c1519a676386688ce33b1c39c463d8c7a19c22e1c5c30ce1131e26386708ed7) (ReplayFast.packedGroup 6 0x1a2470f8a7b0716172c08384c48233008c549850b1832139467080a904ba33dc6168715102a179c0868a9915220cf46908b1d1936143c5ae85a50172199c6d7862f0d86385c005837506fa170c7208e8f1436041c41f8a7b0de2131470f8b7b1c05041e4e88e2b1c5a22cc45684430c2e182c3f780f7892e0ffa05cca9104d627440868a99023a2a4408680c700462a4c54c833d04d602e45348e031a42142c67b8ce11936143c5ae8c1909ca02a412e8c2d0e2a20542f38b1d0b4a03dc6e18baf00160dd41be8e170b86298c4db8e410a8636bc083814f152e008c0838421021a2a64548833d1a422a4c2858cf719c2031c64d850f16ba306427280a904ba30b438a88150bce2c742d280f71b862ebc005837506fa385c2e181c91c820a7c34f86430a9a0e7c41f8a7b071605dc0118a930a1633dc6708c9b0a1e2d746168715102a2c7408c41779c3e13142e58ea3022e05dc21384330545053e5cf852f0d1229ec203838b0b960ddc751866906a208b41c0876d08ba132438286dd0e1200047158e2d0e2222c4454861d0bae06fc21b40b9851e02e40618710823b15442cc861d0e21041e6d78023021a2a64548833d1a422a4c2858cf719c2326c2878b5d18321394054825d185a1c5440a85e7163a169407b8dc3175e002c1ba837d1c2e170c7208e8f1436041c011810d15322a4419e8d211526142c67b8ce11936143c5ae8c1909ca02a412e8c2d0e2a20542f38b1d0b4a03dc6e18baf00160dd41be8e170b8639047478a1b0d3e190c1cf883f14f61bc426281191c3d041e5cf852f020d046620d8e02821b2a4454b810d0eca2e9454a824513a2110a086ca9700462a4c2858c1909ca3384054825d19ee002c6168715102a179c1ba81190b3e3a8c0a78a951b8a10f43338237021a06440118a930a1630642728ce10152097467b8c2d0e2a20542f38c11152e0c4c72085430606326c747850f16ba2ebc361811c829f05fc54b80231526142c60c84e519c202a412e8cf7185a1c5440a85e700160dd4086837d032204644e8859f1d462a441898e410a86053c64d850f16ba06dc6d786170b3106de747866f1c0505fe54b8119055a11fc4e88a570b3e1e4c0c98b19183213940118ce1001602a412e8a930a1633dc6168715102a179c36a8dc313a22a5c08c859f1d462a441898e410a86348458e8c9b0a1e2d745d7814f1d1e0a520a7c60f0605046660c84e500463384054825d00162a4c2858cf7185a1c5440a85e706ea06dc54b82ad0626031c2a18a751402281c69081c904862c7464d837d0a1e2d742d28119152a371411b8bdf175e1d842888911029e05fc0dd820b0e5631e436e8063043a223428083e70426000c4e986a68377031c0118a93036e29d454b8119152a0c4c15685430a1630642728ce10152097467b8c2d0e2a20542f3800b06ea348458e837d1936143c5ae85a51b8a2ebc0a782370a222c144fb84151522274c30b80230c1212744db85bf10b61f7c3f0857d182e15b42b880d50ab9053e54a82370a223a8c18982ad1c2e1d84522830d17be199c12184151c8220840f58e8f04162964395866b084a31e40a7827504e20eec1bc84f082332a4c06381b714c6281c5348a01152e0ab4189879d121a046411b8b050a2221544518a350cb6317a08cc90d152209ac3ce89d1018e06dc5038a69140226dc44685050a0213ec380811911461a9c30e85d712d6129c0df81f50d9d06de3bb8a9083471d14294417f8046154454b82ad082a2a4c548831300e205fc1e181590e8a035421886230c3a0b9422d84fb07da0bac16b4191846e1a3c277411d836e380a086cce1185a1c5440a850b17a6326c28740c7818e047454c89d3021a2a4208ec11d0e462a4208eca93152e031c31589d300ee0ab40c88a7508aa14743b2847b023a2ab20c8c7771521047652b8911037a1d542c5811c818f274c06384431521031e0118a930a1630642728ce10152097467b8641102a179c00583751a422c741be80770cce274c6568543048a2a4439186170cf6390412a86730b4a031c24e81c70fb637145d786c30346064454b41a3952e17ac70b8c2d0b8623c416183ff0d6a20fc53d87831c062dec70f84c506ee19a41168c9b03760e02063c0231526142c60c84e519c202a412e8cf70c8220542f38d21163a2a4433d8723195a095433985a51c82274c0c58617048a002c1ba837d00ee199c2a18daf0c5e1b0c0638a9914962a5c2f58e17185a326c2e188f105860c742c4868914f6101c3c183770cd208b41c0876d08ba09946e2879d0f9e1f243fc8711079217cc50285bb034506ee16286d8834715644b340c7818e008c54887230c2e0914549807708262a5c10585eb0cd60c4c18d84ef17be2f943eb852112220cb419481bd0b16085c43481cd121211dc138874501aa0eec64640c780462a4c2858c1909ca3384054825d19ee190440a85e71a422c74548867b0e4632b412a86730b4a390430b824500160dd41be80770cce3a3c54b85eb1c2e30b447880c7038e1f6c6e28baf0d86170c50d81911c062dec3448a7b0de21c1c64d82c4818f2a4430b89d3004601dc3918245152e17ac1618e171d1e2a4c2858c1909ca3384054825d19ee190440a85e71a422c7433d8cad04aa19cc2d28e4100160dd41be86671b5e18bc36185c31436068c03b82450bd6))) (q (ReplayFast.packedGroup 6 0xab42888521017e0c2454081df1522041c39f85e10251053e1258250829b073c4a5413195321a8c42786ba8253002c548820b076a046c4db844e821b162c0de8670820f002c2b18c7d1222244c2c58670814323c460c8c2d01422dec36d88670bfe19846e240ff8a9a14f2057cb1d182101963d187390c6208b41c085c90a863aea02cc4970219008e0058241076604c200dc5e1136e185c0fd89ee8017002c11b8a9513a209142218a90801701940838a99001629cc62b8a9b0d5a1aac0a6400b80162a5c0838a99152217ac0bf400b9c063064272802319c202a4616871518ca041c02c8d21177a048454c806500162a4415284ff02de06ec21e8dc51c2e199c720801b13a606442218b3d1b5e2cfc60184c7015e041c54c814f152206444e9818b14c605cc54b8065054a05bc27f8313149a19f412480ff043e1d7c265821112220fba057ce8f015e041c6168a990046002c54f8ce109ed02be4338b7b018e387c0948e2b1c5a0e7c45988ad015d04a61b6812882df041c0c7414f820e2a640db8a90821b16b42b94107820e1c8c5484107952e0ab4189810700160ea43b08243029e04341598365041e251c084414f952e041c18983a9029e05ba0b9c065054a29544e985f7088611b40d2800901d603b44bd4107820e2a5c00384ee820f01dc083811d152d041e5488a9513a2019454b8313055a0c240838a9102ee2a52083c59f02e6041a005c00b0e462a420e0c6af0389002e00581c115322e9454b41c58ad6177c2a441c1952e2a4400585eb02ff2a5403b833d023b1b1c3b085c480170194548817f1532002c62b86ad0239002e0bf806515222a6427f8a55001624445628065054a166c0c881bf8eae0842005c17f00ca13fc5488a99054a06ec0db818f152e002c7518219044a2a640db83dd099614840328a5513a617dc3ad844312961ec408887950a7212cc55f41bb921a09ac24041b780ca0a9427f8a5513a6062c30b85f700120644531828705a2084422d879b03e612e4088417f95221c8c0058ea302fe167c54b417f952226dc03284ff14aa002c7518a97055a0c4c27785110ec20c24121852106ca24444ff814f071a08f44a4835108ce03543ad81c4820f041c032400b952205fc0328a99054a2a5c27f8a55036e047400585210a36166c22d83ef1222132a005c065152205fc54c81b7023a2a5c18982a5031e1d740328a9102fe2a640db811d152205fc03281b715320a940c78e031c82002a08ec2a514e61c6c171400b983213940118ce1015230b438a8c6500b234845de800b053a019432c843d1b8a385c3338a99054a13fc4e9818b0c2e1d6c00485a714c6164c6d78b3f1806131c60c84e5004633840548c2d11e21c5463280591a422ef459f8c03068e10dc433811c836f2a440bf8a990323146403282a50146030c1c489b709fe29544e986170bee1d6c2d387b112ce1e5424a418f9532019427f8a9501562434240411d96f620fc70f811c82ff2a44391818f00ca13fc0bf8a63140e2a5c18982ad160a0c24488847107d22a520c7c16f152d05fe3bb8a9082ef244403282a509fe09ac24040599532019427f87530a3a016405a86e514ea1aa42d0884f109a28642f883450ba505be156841510020436156831300ca13fc52a86e30fae15f4342830909de2444290810c82af24444638bde829f01943ad85f7055a0c4c27f8a55061213bc4888521158a04340a785110815053e2778521055a0c4c184891100ca295408c85f70eb604342318511063d047653d84c50716172a08cc9d3095d043603289d30bee1d6c4298746820f12c42fb875b06022afa077c18f051101960328723152102e670b80b8818f1a2425d40b98b121a2470f816e80cb2a5c05c8065046e17aa032ca97152602e4032810d15322a440638a95067a02ec36381d08173043454c8a4b1522041c05c862114ea13540ab40b9804602e454a86671b8a338467b8c2d0e2a2054549850b1a422c7464d850f16ba2ebc0778b7b1c0503be0638a93152e008c05c8a95046e1d8408e80ef1d4637142858c1909ca3384054825d19ee30b438a88150bce348458e8c110cce326c2878b5d175e1b0c70b800b06ea10f42e18a91020e12740868e410d12387c53d838b0232172a08ec0b91b8a008c549850b19c233dc6168715102a348458e8c9b0a1e2d745d78a950cce04745bd8e02823b02e46e280231526142c60c84e519c202a412e8cf7185a1c5440a85e71a422c746088a950cce326c2878b5d175e1b0c70b800b06ea10f42e18e411d1e286c5488107093a04343448e1f14f61bc408cc4c51c5638b445988ad13a6110c30b860b0fb60ffa083c10d15322a444db810713a61222083c0231526142c60c84e519c202a412e8cf7185a1c5440a85e7017237146d78b3f152a2a5c70b82370cce002c1ba843d021a39040638d210ec22c7464d88670a1e1b0c2e18b5d104216243448a7b080e0e2c37885cb01de3a8a05cc10d15322a4413580b913a2047205cc023021a2a64548833d0172199c6908a930a1633dc6708c9b0a1e2d746168715102a2c746d7862f020e2dec70141078046043454c8a91067a031c5498a97017208dc3b0811901de3a8c2858c1909ca3384054825d19ee30b438a88150bce348458e8c9b0a1e2d742d286671b5e18bc3618e1700160dd41be85c31c82) (q (ReplayFast.packedGroup 6 0x2a440978247025a0ab420a831317ca091439b87031182234c466858b00d6054c28084ff0b722a4c107802b0f56018c5a8879f10d227544db896f0ab209f4001849701aa03fa0a9c58b081e12842d6860a80d7162c548841500160d742b18b5100d616e428084cf094216bc2d6857d092a1bbc4df89c113be0b5201ec00b007a0d9c1b489490e6e054c3e58a9482a7002c01e836706d2252439b88cd118e234c1ae8be509b6162c316894b16a21f5c10b411187aa13fc323856f0cb217bc09e879f1842089c57380eb84ae012a01ec03d02ae002c01e84db13fe0ab41898be5048a03ac005803d09b6201446982f503862cb43a08853038903ae39b8309001626344888521000e162c088894b039e06b454887450c2e216201ec00b00ee008c1568313152a24344ff8805082a08045f2824503a22d8c4b781b903822a544e8880509ea075417c8645007a002c27a82ad062624343ce8805082a2f9411181850386054a01ec59b007a03ac38841c18f62129c0ee800b11a60bd40e08b2d1115077639b8309000e14845958335024a06b4548874518e201620a9c88f0486054a0eaca95121a27fc402842d01562a4c54882a5090107164ff8be50389074654a879d13a221e43068a93015618120e2c00b131a0446005811101a2267424a41118f62085c1ed8795085a044454941c39496234c17a8a970b1618b43fb894b13a600ac37783da8383234454b89ff048a0bd41568313061608044c38417119a23044c68a4b0986008c548845901b606ec16d820d1862070410d8a8d16a1070610b871f09ea11e20ddc0950112023c0e18b6e81b7032406d41b983722a5c26d87cb152906e61228ba5152d04de54c8a4f026d064653989d3151207820bfca93036a154c09687b3039e21cc557822302fe1c8439384490a5905fe54c812d155e12342588a970166243452584b70f3a064444b84cd040e05fc50f8a910c262e6a02ec0d5136e24e202dc05d00b62a9a081c025036a040c2aa41b7894a16da0d9c007074d064e01281b5058e26dc54840539b5e199c029876e82df0364656867b02dd063e5e487a30cd206dc116418d952e080c2fe418799c209fc05485db18ca32b45488c9b0cf6301412f417f91fe07dc33f417b952e0c541344125811e02540bf411b8fae14740868be5024a046c1ed412597ca04941ed417780160d4c35c417394aa274c55a817b0a622faa0a9c8b3130900f6486803c8263241409d4125801614742348bdf1222162a08dc7550e81043628e818681b7032c376403d819a00f2067ca57085a064a04bc1dd066d022e5d7802d8cce2dea012c025005a04a45484025804a06ec5488a97046e0c640168617016605cc6008981060a2a64488875b019e28bc1c84025812e02cc0dd808b1532009406d8c01152d036e54889d30c2e2f32012c0b3037600940458a9918022a5a012ca97037609345488097137a022c54c80b3062a0ab41d48b69061624442f089a3057a235446780250935025e0458a99037602cc04b8c01152d025e5488723012e2a4c0dd808b1532036c4c688c711a608dc18c8a910c2e2a5c1d48447037a063204bca9103762a4c0458a9714ae2a641e88237063202cc156818f16d2123c18583ab0652062404b40db8376022c54c80b301b6300454b40db952606ec0458a91152e274c06d810d119e0782086c0b3063208dc54c82ad06160cb419483a9005a274c30b84bf0bc2111c0c789b703c229bc53c8a650ff6025c52b81bd0236073c0d58493037215ec3c240db93a6185c2df4097881a186437482c88117022c0dd8a91152e292c25a80b3180229cc04b87d50fa628940a9409794e6274c0f0408b952e2a4404584b5012e121459e40978e4a06ec059831510320aac1578a9101160f3c1278a7513a60f9449181b50351022e54b81bb046e2a44394802d01660f3c39283f906320c1448881c5011606cc0e0824f131226641a08c9b04ce0c9429f8a751a422ef46d78c2d021a159c0928579061e27d43338e41149612d45498e170c2e289409889a50ff63714551886705d21b0c3b5883f14f60e2c0e08aa305d2380c5bd8e1f098a172c7518427012e06d447c816105bd022e127898914d2298c5258a9114fa321c64085e1144a07544b4896b0d761a840bb80db01d603b40458868838b08dc3928b6b055602b405983cf038a093a0e3c923160d071653a89d31522185c05985bf124606d40d441b3877615da0c4c1b309bd025e551818905ce025a0e0c1b904b506ee54b81bb152a02cc2c786fc83772a4454c84b5152a1bf43e787c90e2106464238190836f0e042a1876c8323214441b418f87fa2a620c6ca910bc21cfc2c585cf092905fe0448aa282ef16d416041738c2e1d6c4e985f714aa0d8c38d8129078e0a1c34b89f104360632086ccf7152604342b5416f980a07020a9c6a10875009627a80248253185c4e982c28237241415484f5099e0fbc4538153115e11cc250866d0be614ca086c5db195a2a4464d867b180a2e9a083c51309a1006e00d8a97020e1eea00dca9700361eea083cbdd0e4a002c1568be509b6149c482851f0219006e0838a990252002c00d83b504162a4430b811b0f4d006e54c8009090a145c548868b0c2e006c38985d1042219d433c8a6308de141a094c5170ee9041e00582410ec20c4c20a84690e6e) (ReplayFast.packedGroup 6 0xab4027859f136e149c24a8a930fee03445058450809f019c0058001152e01dc0b8802b00422a445f283db01a226dc24a40498042019c0008a9100162a5c03b817100560ab45f2875b1526149c09483da8043019c0058a97005e2a4400d800100ee05c45f28313082a0ab412080030b5a043425280f7023e252c5ec81e90a02073c54985fb052e149c2b18021102e265432a874c804324243a281ad025a248c4c281ff042a0104010815c805f148428f8736805716ac27a858b0d0a148439b4015814a2a42006c01b152219ec60c88f1185a326c1938b7b19c2219c0508dc50a160fea000c00b0482000405e800d059a2a5a006c00d152a012454b8be50b3e198c32f82f0801b002c093802b0a3e019c00080bd005e069c0e78741152226dc009800d002a3144549807f14aa012415c817704822a5c02c841506261ac410689851862085c3ca8106805f019c0248a970b3e046a015c00b000202f412082cd152d000600080490016049c120802b00ce2a5c1568415062608045f2807b16d2167c40282ff15020d9c1b4821f017e2a44121830b08b20164106804f117e27c406d85d7005e29844db849f186224f45b18298805f2a543ce8083005e25bc2f4895e805f04c40178298809f2a5c102820d0e06090c0058127110601c404a821f024e023c0dd809d078a26dc618805b1192013c610889702721b9c02e851280e30b5c03a80710426089c044820d043e002c1ea8a61009e26dc24f82590ece30842be81390dce05ac51c4089952a196430383828107277454a405d847e30ea02dca9509b2198c3ce89d101f21a9a02cca97082a012417f800b04820ab4189830b012a0804093802b05b6323c044808f037601d404e83b31492112c1648271054e1362000c0490016049c120802b018a030c05b80010f362a5c156841506262f94402836912921cdc38189f107460e4444b820d07de2a4c15a82db009614040e4820f05020f9c35f40498056012402c884d13722a5c1068313056901660158a9104da0124110800d001602f402c8a931076004c54881270c3e1d3c15c824104222c8c2eb805b0e3a1d243ac8a970992105418985b90ec21d4415a89850a022bac2678541041a22a450f87dc80b70884005883b14ea15d202cc049017a0884525800b024e13fc323805d009202f4033800b024e191c02d8a9500b22a4202ec463042217d431b81691075016e2568aa880b3019c02480bd0572002c09386470a360164072800b024e012405e8459092226dc033851b0c8e13fc525819b152e1d440b8813c80b316dc14d890507bd012654b805900f6020c02c80490f3a01744238658809305c402c80910f361e7c005820106260ab402d8059024e012403384ff00160d9c1b485631292087c3a8864711b901264ff80230c6a08f41dc8a910d362cac024884713f603fc5ef8945024a20c454e40498016049c033869b165608041898415055a292c12080a7129203f4024800b04820bec14180eb078101261868a4515460234119804903b1029e088873681230174423839081072a5404188470cb1020e54a890d0f3a0c4c15684ff001600ac121856313a207543da8b870afd01ee00585210a3e1cda02ec1710016049c1d782010626105415680591496090400d8bdf04861b5c1868a45083a158c59589fb13fe008c31a8423024a2a8c5488149153a0b5c04882a5041a01d422d8b5500ba12442be8bc5154d0126024821280b70164005812700ce1d3c54b82ad0a4e016c3ce89d100f5016e54a80a71522241442383910f3e03bc1b383690d3628a202cca971526072402c8a950016049c12082ad082a0c4c053884700b61e7c077836706d20fcc2b189490216220c027808315cd016e5498059152a0ab40058201062610541e88a4b024e141402d8a93055a0c4c00583d10392292c0938241005602fc44182970486187c381830b14ee06c444683291626140462185690c6a021c2a6817480b7158c011840300b6001c59588e715460b8416b8985029603ea077c313082a0ab40058a9507a2090400d8023080608f402d894905f603f40778282814f002c1008313055a0f44093824104861b5c18685631656008c2018aa280b7002c09382410c3e0c2c1948a5e80b3274402c80a7001624343ce8a930e9e07245258a91152e00fc20a852701fe0be435385f9000616b424b863f040a31ea02cc0a700162a4c3a7801b152200fc4db8a97082a03fc02d80030b5a016424b807518f608142a6815901aa113a02dca9100562e8c0058a95152e149c10083d107aa292c09382411656239c366856313fe008c2018635085210ac02d8329120a0a143cf86a681ff00ac503884f109a1cb2053c2ad152d01ae3098a79136e057a033c067001602ec54b873709b62a5403b81270c4a2534548406780ce02ec3fe8535014e2a544ed85bd0b7e2a42033ca910a6a0c640338535048202ec18c830b064201ac29a855f014e0e4c54a406b8b3e2a5a033ca9300ce1adc09f40638e823134182405b8362297c18b8330807b2a4437c890880572a5c005801b048a0ab45f28313082a00f4096812f024e2a4403b84db005604d429080bd129206740d083090ac6092c3d581ff00c60b74488879f0b1627545b1896f0f6215f400188530942084c3ad850100b62d12015c00b003600f4093807709b6)))) (q (q (ReplayFast.packedGroup 6 0x2a5406c8005025202cc5a589810eb613fc09e84a1141200dc01a4005801606d45488001004a2a4c2858c9b04ce3384054825d19ee0014133800b064a02cc0538776800b20542f38e03152a00143338dc51b5e2cfc601800b00a62a44549850b00f2390454b80730c2e26dc70b84c700322a4400089b703fa060200ccd21163a219c5bd80c71c3e29ec1c58049098a38ac71688ad116621a413e85dd0031012654b8a95001602cc06c80010226063c75181050ff61bc408181190cd601bc4814019809225f2002c001004a2a4c2858c9b04ce3384054825d19ee0dec00580b300da179c1ba843d0002001469081fd0eee2a42002c001004a338467b800b152602cc036850b1b8a02bc54b80d900162a5403c8001005a2a4c0598e171522185c4db849d14120094039808b1b8a03b47208ce10cf6044c64d8e030cce300c263811503fa023404780a716960c4413787fb13ea32b461681cf101230140b78853092a19cc21b80050f022ebc41f805f0032034c53d821307161bc410583bd04e504563bb8a9080db2a4430b8c9b04ce205419280a7083e189c0c5401980da231400c80d50461017e039817d00be0584476823081a7034c4be8bac81b32a5457980d881db244406cca97152226dc03c861701b2091459740e388ea091406cc00b0166132a03cc723152100b65488617152e00044db800b005a2a4c09480c501c609140768141004a01cc0da80d90182152c2a3885909962ae4227891101aa01e41978a950f920e5c04a81e509fa153c20b840f0dfe0552071ca910c2e26dc59740d980ba1f4c0954079952604a43ad84ff014a103c0eb81b7042e02540b2402d9522185c4db8b2f0a3a2a5c03c8e170182390464d82670002009467080a9001601cc54886170cf626dc7018d210a1a09bc0da8c2d039203640b78187195a04841be80e3180a131c2a5854710b2146455c844f0d6a03542eb883f15f2059c1cb8b3d14f63a3c3398dc510420e2c08a8baf005a1c1a03cc001152226dc02e88d30b0d01ae03c8179151201ac54841359522326c13383250cf632b41ac86af0c05046609a8a9700e62dd41e940b787d62a62051c0b701460462096c12d00021dc201ecc89007901363ad804c80cf019c54c412b8252180208ac3990de1044e18a800a821307f409b40978866025a049c02516e9022e0128564805b00b420d407b8116106a036c02500d900e61558a96801f003c1558a96801f030417e803905ee052c54b82ad0166002c03d80770eb6252405d894b09fe168408980931052248c00782230bee1d6c0948a9113a6185c415828709660454108892b150604243cd839b044a1b22089c5f702521aec02c8091152200244e9819880f725240598039152e0ab417e82f70eb6003c005812b018202ec4148a9507aa071c54889b71522002c54a83d51296003c004807b0c2e2a0c089810901aa086423b82250ca219e447480db101504b6096822c82970aec29b414994aa0fba09fc923155d0096012801a826b009400d41318036338460c84e5015104b600083808107020c54c407180e22a6203ac075153104a65278a98824b1cbc54c41238ac22a6208fc7511531046e2a88a98822b11b454c41118ed22a62086c4f71531042e21f8a98820f0e4c54c400980122a6207fc711153103f637d8a9881f7111454c40f9867a2a6207bc2cf153103ce1e78a9881e3262c54c40ef91462a62075c8dd1531036e2518a9881af149454c40cf82462a62062c6111531030e5628a98814f1bcc54c40a5883a2a62050c5071531027622d8a98812b118c54c40938d5a2a62048ca1f1531023e5318a98811b29a454c40898d8a2e5c5a640858f2a0dba041c9050a3e162c54888690fae185c23b857d0bae2f640c8407f848a1e7c3fa8aba80cf29cc547404f876e045201dc46b1531007e0338ad8803b013c54c40198032007400f803a80f71d6c0b94075908e18443ae407194ea2aba033c3d518dd018633d8a9080bb29cc54c405b8b5613d400580770472202c626850909661924495405994322a6202bc8471531013e42383f4809b241425284ff0b5101260be88ec807b24243a2803d029a06b2023c127035e239a01ac1b5047500be18c8021921a260c55b4001800200940da8a97055a105418a80730a7605ec16b804d010a084c010803501ad00860008025152e011c02480210166019c2d98ab3009e29e428f80d5005e1ff44058adf134e193c23b404f80ce000454b80250166147c55980d500422abc20081cf0ffa202c54884770c9e2832024c001004a2a5c156817b1566018402b861a808f000401281b5152e14ec20a82ad062a01cc16b804d02f6021410980f101e6000c5c780930166019c4ff8047152e00040128805055a019c05983150e06105403982d702f616cc55980d50042147c44985c103262b7c4fe802f0ffa2f642c3880b134e2a2432e85cc808f30041838a95012a0ce419d819705de0bb42898183019e0652010c021000202cc033802f1296147455788bb048e0f1c5484021952200040598021005f073c3aa840080432a5c00080251566035415681b5171e0c540598067096e2f9438180450a3e1d043d8802101a21e5417989d513fe011c627402b8f62008643482170bda178a000ca910c2e0124010806700162a5c0178a91000201dc0b8802b17ca) (q (ReplayFast.packedGroup 6 0xc4c049830480333a8c00d8ce102620dec007825d003e2a4c28585e706ea36bc2bc80071d1e380c2a18c1900321e3c013800107c206f400d8ce102620dec007825d003e2a4c28585e706ea15e45488617000e3a3c701800b024e1d3c053803d00961ad46168083021a39040374027826a176436d80530d120db200cc00107c206f47518daf1522185c0038e8f1c06003c549801b0262097400f850b0bce33840058027024e1d3c053803d0d6a012c61680830b16043448685d90031009e000800f15262a5c014800b00ee009c2f5806b0626163405d82ab180d009e0008e03003604c4007825d003e2a4c28585e71b5e338460c81350bb21b6c3448cad19360f840de80071d1e01840418e4114f6009a028c0011936018400d800f1526142c67b88f119c23064656807708ae17fc5ae8c2d1a4201ac2f5404b844a003c54981c90016049c5488a97005200e42f5811d06922a5201cc0010052003c549800b00d62f740838b0300a2038406e849907ce0e6a013c001003e006c549850b19ee33842878bd31b5e1b6c1f085431d4606f45b2812d07b2218402a88210e1e1182010c0010cce380c098800f04ba007c549850b0bce169460180071d1e3a8c05b80199b8a01ea003c0010032140c54b820b00520f8400580d702360fc42f58313099200e401387d70afa001c1aa82ab00f20c2410e891109c201d2003c0010096006454b850301ae132401c8313001600a42f5892300da019401080bf06ae000400c80d7152e0c4c0058503005217ac264803907c2248c025806d00ca00844a4800712521a1c2fc81a4800f000406b8313001626d4210800f152624440108aad000e2524291810100fa00940b1407d9336283c0d6407597b20842036c001023626d4060851d0a3206a411f8a0e80cb00041f0858b014d012e0008a970032140c06b84c900721f5c1f080270afa0c4c00580290bd60fc408d89d3126624d4496806d0bf217cc2cd821117b224440108aad017e0aac1ab83b11246022201cc14f0015006600d8a970842082c00583b5001e2a4c0148019069600e406a819f06fe2b441ca403980722a5c0078a93152226dc03a40199b5e006201cc00107c22a5403b879d13c200e407889650cae192c492892d04f900e600581d300ed00a6054800a8033000454b8ea3001e2a4c1f087d7037a15f40258019126224a449980ef00ea2a5200cc0011c2e006c670813106f6003c12e801f1526142c2f383750af22a5c00583b51c060f8460c84cd08a621ac69089991c822c7437e824100720c4c3f185d90bd61bd45ae80291522326c148862f0db607345a38373011a1ad400c882114f62f24382838b0e12019203ac00b0472006c210820b076a0c4c3f18683176e051c227404b8002006c210820b00160ed40078a930a6e015c03c824106261ebc3f180870096127c10981a318f50136385809e8073003c67b88f10036002c60c8732801f00040268039018213fc3ad800b015e2a540078b830b4e17dc1f08a97155a31343d881a5000213fc1f0804d015e2a54007800b155a24440618b83007203043ab80950fee17dc3ad85a7189a1ec416c8313017e02f4120824b1506248c0e38bd1152226dc03e861700ea021424a407b975e39042a18e0300f6385c0468e1f14f613145b28861013f0f640964039809a002c00783a7152d003e548800f06262a5a007c00100720134007875b0296002c0578a9504820f8423e8ab70b6e03142c140398eb600e41898a9680730004026814b00160364120800f156e02943cf84ff07c2103c06180af152a27d423e830f0072168c443859d01ea04f42d984b3044e1cf4131828d0736027c000800b048e248c0678221037d027e0d389b70352297c24a80e501d605b404f8a9681b3000406c814b021103660268a970366002a057c4ff121a013454b879d07c6002c41483a680f3002c06083a6809b00040058057009a08e432c8a94809b000402b86590002241402b80a5009a039c3ca879b01b202bc071404d80020f8400585f7152a013416c89050a3e03a43cf80d900f21d5a074c001120a015c05240e78002321448280570356029400083e1001617dc54a804d05b2241428f879f01b2037c3ab40e38e8a2a4443486150739037e06f80e104f50366000879b00ae017425e40af920a147c1fb84ab015d0136000851f009a24143d883f7095613fc1f080c3015f00040858a90803f02bc00d8ce11832326c19f881519ee01843578359195a2a5c0008c2d0016090418980bb003e2adc08f80a4818f00041f084e8815f006c6708c1911e2326c1e640a9848a08e437e40a795221f5c30b803d07b5023670b808c8127001c690404d8b5a0132047c9050b1502360638633107d00a662284c70052176454f8b1c80f303a4073406f943601a62ec806880bf385c02f406d925a258202fc63d0d95014e7018e17098d01260da8092805b2a5c155818c8033380c383882118ba19ca002c001152226dc0058a970c2e00b403c80ed000a03e44ed847501c609140da80b3015a011415580190c2e26dc00580f908ea091402285370f9e1f244ed8129024a025440884fd01fa0cac08e850d0e62103c2a787f302a210140994019952609bc1a7850d039e256424386650ab6155c27d816b072d0016076807900162a5c5488001005a01cc30b8113136e) (ReplayFast.packedGroup 5 0x1304004886909ea19e4189849d136e0f842c5891111fa2adc18480bf06be052c3708bd104c2050c02d84090e8622bc117401d800200540038a91001a1304004857d1d1e035c7208a970a06199c00d8ce102620dec007825d003e2a4c28585e706ea002c01485eb19ee00641df8bd306fa01442d2805f1436380c6018c9b195a385c61683130ec20fc408d8617136e274c03088f10a86306428a827d046a17cc06a87450e6a166c10880ff154e34845ec8dc502fa026c4888ab7058a25f40698309017e02e41bb82ab07620084491836080130004004860904520164048847304550066000800b005200540068503152e035c2f58a910c2e0024003800f152600fc3a782350ca2193433c88ef1016036c30440159522185c06480cd01a2182a006c001152226dc4e98a97001e2a4c014800b0032008c03b83cb001a072c04080970bd603dc035810700ce1f543e980150f3e01fc06f839b05160a340d5810f01310056000890507c2223409c85970b2a1642006c01b19c204c41bd800f04ba007c549850b0bce0dd46d785791c06008c67b83bf17a6176402980770cce32b45488617136e001c74780610a86326c006868906da0074290851d0a3e00546908e411c2e1ad42308a7b00aa1c1434e86930e12013200ec01b19c204c41bd800f04ba007c549850b0bce0dd46d785791c06008c67b83bf17a6176402980071d1e01dc3338cad001a1a241b68029152e01440058a910c2e26dc00e800310b200f433b8745074209f406a8aa70a9a0c4c5db401d8072000430b89b70012274c1f080cb0f2a25b4013896700ae241402e801d0be610d404884e709f62f6444c85b1112a07b423984ea8073185c013808f0c15008e000801900363384098837b001e097400f8a930a16179c1ba8daf0af22a4430b89b713a6001c7478e0307c2002c01f874f10b21ad40118001001e2a4c0e4800b024e274c5488a9700520204088803903c217ac08e8a95015603ec3e480fe804730b402580010016003c549804719362a444db8617007e21643a7811703922a5c014801b0a1633dc67083e10a1e2d74690809300d61d5407d81fd09aa047c16684cb06262f5c3b1891106520cb403180990c16008c146812315060e140218482809704342ec86db00d21a241b6802700ba023c30587b10f2a259c2f9865f0cb61c34273402780021ad40038e8f1c060f842a18e4114f61a7470b8e1f098a1a4c09683d90e161c243828821121a12c4135858b02761ec406385f3013a03fc44f85808033000454b800f152600a400d850b19ee33841f0800b037a326c00c8051024e1d3c053804b0106143c2c58b5d1222))) (q (q (ReplayFast.packedGroup 4 0x1a00bc13f000d0026014800913a60784548400980121f2c0068007152a091401281b50f8200040138017082e2a5c002817d05120074017c00d000e0c8c5db8144803b001c01d83a1155d005e00381b5004a056c54b400d800e2a4c27f80b3008e00340038a93008e007405988f2801b028c3fb800d005e0522009c0070026005c09f404b800e001454b81b5009d011e54b8005000e02cc00a8009074d010e004800701662602008c0070022005c12988b8807f1534635863a807b1adc003400180020f8201dc00100d500e600081fc8053000402e40278002135a011c00102fd00860008070803f0004279401d800202d200dc00101e500660008a31153100560008536801f0004050400d80020252005c001007500260008056800f000400d8ce102620dec007825d003e2a4c28585e706ea002c0148015001a140c54b80d719ee00641df8bd306fa385c3b08e410cce0fc408d8a91000e3a3c701854300a21694601805f1436007433b86b5107e29ec34e80210496248c004859b0bae01b2004c001001600a454b8015001a035c3b0850307e20064028801f0036003c549850b19c217ac67b83bf17a62a4400e86770d6a150c0038e8f1c82199c098837b04ba179c1ba837d0b4a017c50d8e031806385c41f8a7b0d3a008412589230796) (ReplayFast.packedGroup 3 0x1ec400c815b01aa00ac4db81db1279002e0048007016600141268a970022005405680170086007401082cb07ae007c3e2800a803b0024003800d000a02cc18c89f5046e0c4440c8025036a1ff454b804b00e600440458015031215a43c282c911922a445db803719160afc01788ed007d003e0048007000a003c00980b3155e04bc5f38a96801f2a5c007801c802b00240038045055e248a007c0070012003400280150162003c1268025036a001c54b8421056e01cc0028b75008200c41d88044802b001c0398048801f003c00380730091003e0038209062a01cc21085fd091600541d8800f043e002c00f401d805a)) (q (ReplayFast.packedGroup 2 0x90418c80730ec200441d8803d006600d433f4003800a00240038a970166004c557812f075a22e2000ca95152e00240038005049a011400480070002001412680ad055600e400b4001952e002400380b3000a006c012800b036a0934001800f062a17ac0228073002202b455b80170a3a162c54885230002) (ReplayFast.packedGroup 1 0xa00040048a968003001c0068003000200144398a910c260dc2004c001000e008c0008003121a1474004800d0002000c003893b0166))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40090000000008000a000000004000000084020000824100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40090000000008000a000000004000000084020000824100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40090000000008000a000000004000000084020000824100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 59, 77, 86, 91, 122, 157, 159, 175, 212, 215, 226, 229, 231, 235] 0x8a40090000000008000a000000004000000084020000824100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
