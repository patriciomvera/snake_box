import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe61ac31843) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe75c7250)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1bc3382f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x121892)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x102dfe260)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d61bc3686b) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbdd742e6)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15623c45883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf5de4258)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da394668ad)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdc5b124a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea1cc2a853)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2bb))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10de14426)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xb4d62234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee5d5254)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61d439833) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd4da2246)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x620bc1682b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x10960b264)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b43582d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11f80e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x640a813024043084)) (.fork (leaf 0x12223c46889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfcdf23e2)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xee1cc33857) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x12781e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x17e2dc4f897)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11361f26a)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde19c31847) (leaf 0x138840))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb0d5a2b2)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x10c17b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea5cd252)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd0d9a244)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x105603262)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023846e8a1)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5702e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12e8ac)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ea1d439835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023e440879)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x110e1a268)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb8d6a236)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x112a23)) (.fork (leaf 0x13224444809) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xf1ddc256)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd85a9248)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x20230440841)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x133836)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0xe21bc3582f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x10ca17) (leaf 0x120810)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1322240c809)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xffdf825e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe45c1380)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x115623444)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xd219c31827) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de3ac678cb)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x129822)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xced96242)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xea1541a815)) (.fork (leaf 0x1ae27c4c897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x103e00260)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61bc35863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbfd782ee)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x85)) (.fork (leaf 0x15a2744688b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf7de825a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf21d439835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdd5b324a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xde1ac33863)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1348b8)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb6d66234)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x18622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12b8a6)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61dc39863) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd65a5348)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1622b41882d)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10a60d264)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1da1b43584d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc758723e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x12620c09803)) (.fork (leaf 0x14224446889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfedf625e)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x106a0b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe35bf24e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3945a8a5)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x114621440)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xce18c23827) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xb2d5e2ba)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239454869)) (.fork (leaf 0xf61d439863) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x14227c1081f)) (.fork (leaf 0x1422644b889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x106e06262)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc357f2fc)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x79072)) (.fork (leaf 0x19e2444788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfbdf025c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4748b1)) (.fork (leaf 0xf21dc39857) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213425845) (leaf 0xe05b924c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba3344e88d)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x111e1c268)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(prev h 0 6 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21a433829) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbbd702de)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x110a1f)) (.fork (leaf 0x19226444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf3de0258)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12589a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xa213c2684b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10ce12422)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce31c53867)) (.fork (leaf 0xde1ac3382f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xcad8e240)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2744a893) (leaf 0x151872))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1308b0)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc5b8b3)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11762726c)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1a433863) (leaf 0x1378be))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3ac668cb)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcdd94242)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xba1540e815)) (.fork (leaf 0x16e2644b893) (leaf 0x152874))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1035ff260)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11d88a)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023f460881)) (.fork (leaf 0x13a2444688b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12d8aa)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdcdb224a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf61cc2d853)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2bf))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10e615428)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c23746689d)) (.fork (leaf 0x1ce19c23827) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb5d64234)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x12622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc214426811) (leaf 0xeedd63aa)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc31853) (leaf 0x1418d2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd5da4246)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ba2844e895) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x109e0c264)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1b43582d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc658523e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16224447889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12f8ae)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1dc33857) (leaf 0x14c691520))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xe2dbe24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee35c5b897)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x113e2043e)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee19c31827) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1021f43a86d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeb5cf252)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23a472869)) (.fork (leaf 0xee1d439863) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd1d9c244)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e27c4b817) (leaf 0x154878))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc2d7e23c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x5d03a)) (.fork (leaf 0x19a2744680d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfb5ef25c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1d42a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdfdb824c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc4087f)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11161b268)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21a433829) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19224444809) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12c828)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1e61cc31853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd95ab248)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2744681d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x10c611266)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21bc2782f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc9d8c240)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x19222424809)) (.fork (leaf 0x16a2644a893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1288a0)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1368bc)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xd219c23827) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c6b8d3)) (leaf 0x1111a5))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c437851) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x122814)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e27c4b893) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x131832)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x87)) (.fork (leaf 0x19a2b44688b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf8dea25a)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfa1d439835) (leaf 0x146685508))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf61cc35863)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x110619268)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(bitC h 17 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13a844))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb7d68236)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x18624c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf0dda256)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61cc31833) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa212422809) (leaf 0x124898)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2844e81d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10ae0e264)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3a473867)) (.fork (leaf 0xfa1b42682d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xc7d8830e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x18620c21803)) (.fork (leaf 0x340580a012223846010) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xff5f725e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021e42c839) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe3dc037e)) (leaf 0x10f1bd))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x17a2ec568ab)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x114e22442)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 14 6 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ce19c31827) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11a804)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214427811) (leaf 0xed5d3254)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3ac5586b)) (.fork (leaf 0xea1cc31833) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x15a29416825)) (.fork (leaf 0x1722644a889) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1328b4)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc4581300)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x610a212422843084)) (.fork (leaf 0x19e27c4788b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfc5f13e0)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfe1dc39867) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xda13425845) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x17a2d44e895)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13583a)) (leaf 0x1ea3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d21a433849) (leaf 0x13b846))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbcd722e2)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x11e23445883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf4de2258)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdbdb024a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b7))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10d613424)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcbd9031e)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xda1341680d)) (.fork (leaf 0x16a2744c895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1025fd260)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x117e2826c)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 5 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe61ac31823) (leaf 0x13783e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c668cb)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfe1ec3583b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe75c738c)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde19c2782f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xcd593242)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e2644b893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x102dfe3fa)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61b435863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11d80a)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023fc60881)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12d82a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdc5b1360)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10e615266)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb5563234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xee5d53a8)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61dc39833) (leaf 0x141852))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd55a3246)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2844e895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10960b414)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43584d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11f88e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224447889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12f82e)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xe25bd24e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be35c4f897)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x113e2026a)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb155b2b4)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021f43d86d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xeadce252)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23a472869)) (.fork (leaf 0xf61dc3a873) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x105e04262)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61ec35863) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11e88c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x5b036)) (.fork (leaf 0x15a2744680d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xfadee25c)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x114a27)) (.fork (leaf 0xf21d42a835) (leaf 0x148689288))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdf5b736c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023f44087d)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x110e1a432)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb956b236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15224444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf25dd256)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61ec39833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd8daa248)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xba15426845)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1338b6)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c53867)) (.fork (leaf 0xe21bc3382f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x120890)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x15222414809)) (.fork (leaf 0x13a2644a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xffdf83ee)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x128820)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x17a2ec5a8b3)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13683c)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ce1a433863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba36c6a8d3)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1298a2)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d239c728c9)) (.fork (leaf 0x10616f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcf597242)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x103e003fe)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61bc3584b) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc05792f0)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7)) (.fork (leaf 0x19a2744688b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf85e925a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfa1d439855) (leaf 0x146685286))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12681c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xee1cc33863)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10fe18268)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11b806)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14624c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf05d9256)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61dc39833) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212423809) (leaf 0x124818)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2844e81d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x10a60d418)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xe21b42682d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc758730c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x14620c11803)) (.fork (leaf 0x1a228448889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfedf63ea)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e43b859) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe35bf37c)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee39c5b8a7)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x114e2226a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 14 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ce19c31847) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb355f2bc)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214427811) (leaf 0xecdd2254)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3b47586b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7a0d416825)) (.fork (leaf 0x1722644b889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x107607262)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc3d802fe)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2102202402803004)) (.fork (leaf 0x19e27c4888f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xfbdf03de)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21dc33857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be33c4f88f)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x111e1c436)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 7 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d21e434867) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbc5712e0)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1922a444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf45e1258)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdb5af24a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xba16c2684b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10d613266)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcb58f240)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x13a2340e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x101dfc260)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da394668c5)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11762744c)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xd219c31847) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be36c678cb)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23d4728b5)) (.fork (leaf 0xf61cc3585b) (leaf 0x148860))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe7dc838e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xce595242)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x13a2540e815)) (.fork (leaf 0x16e27c4c897) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1035ff3fc)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe37c6789f)) (.fork (leaf 0xde1ac3184b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbf57723a)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x5)) (.fork (leaf 0x15a2444688b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf21d439855) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdcdb2362)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x20238440861)) (.fork (leaf 0x1be2844f897) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x134838)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb6565234)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12b826)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xee1cc31833) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd5da4346)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2844e88d) (leaf 0x15687c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x109e0c416)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xda1ac2682d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc6d8623e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11620c05803)) (.fork (leaf 0x1a224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfe5f525e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e634c59873)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da394568a5)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11462126a)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb255d2b8)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12a824)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239464869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1422741081d)) (.fork (leaf 0x13225c4a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc357f23c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x73066)) (.fork (leaf 0x13e2444788b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xfb5ef3dc)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c4778d1)) (.fork (leaf 0xf21dc39867) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x17a2b44e88d)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11161b434)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21c434867) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xba56d236)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15226444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12c8a8)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd9dac248)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee19c2b847)) (.fork (leaf 0x1ba2744681d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ce12266)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de39c53867)) (.fork (leaf 0xde1ac3384f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xca58d240)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2744a893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x130830)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x17e2ec5b8b3)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x116e2626c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1bc33863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc6b8d3)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe9dcc252)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c428831) (leaf 0x140850))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x122894)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x4e01c)) (.fork (leaf 0x19a2744888d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x144858))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c440871)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x110619430)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb8569236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x18628c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf15db256)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61ec39863) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd7da8248)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xf61cc1d833)) (.fork (leaf 0x17a2744a81d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10ae0e41a)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1da1b42682d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x10b13f) (leaf 0xc8589310)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x12222408809)) (.fork (leaf 0x1a625c49883) (leaf 0x150870))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xff5f73ec)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe45c124e)) (leaf 0x1141bd))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1da3ac568ab)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11562326a)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x139842))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb4561234)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214426849) (leaf 0xeddd4254)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1e61d439863) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd45a1246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xde19c17827)) (.fork (leaf 0x1722844c889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x108e0a264)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21b43584d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2402803004003004)) (.fork (leaf 0x19e27c4780f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1dc39857) (leaf 0x14585a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe0dba372)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ba3544e895)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1358ba)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 17 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1d21a433829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x1121ab))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15623445883) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf55e3258)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb035e)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb215c2a853)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10de14266)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1bc3384f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x121812)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2744c895) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1025fd3f8)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe6dc638a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de39c678c7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11862926c)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ba11ec95504ca08f22e3c23d12a9171616082bb0731156616585588b87254c49186908b7f2414475459f8c2a0e7a2cec3af0bfe18b42fd459b847a26bc11b459987160e1c1d04597834a25422cac00911a224644a045818f1e27fc3c9457f929e021412480da8adf1e7c3cc83a28ad71d8c465878c8ad316fc4a745658fd615922b3c817101e25922b2c7ed0745158e2e1894e8ac314ec29f8559858a0e622a2c0ff02020e822a0c7b10f6a0e7a29fc94f0a760f3c1cc853d85160bca19bc33b066e0e6229dc94f079e14e603d80d68a6f0d0419f83988a6b0c3c18a83a08a6736dc6e344a3894630aa298c4a3185114be2518c268a5b128c612452b8946308a20ec41d168114a620e8b3e8a4f107459e4525883a2cea290c41d1671116622c8b328a3f1164598451d88b22cba28dc4591659146622c8b2a8917122c58a451589162c4a289c48b162114462458b0e8a1f122c58644fd80162c12246c48d156913b62468ab289d7123455844e9891a2aba136c26d152911d623a8a8489c711d45414489891229da223c48914e910965338425088e296226bc42514a913464a687368987253430d44c19292182a25fc803140e201a25ec957123e12ee399887a89731f1441a8800895b253c01e80d689530d1c1cc44a78bd217ac4b244a5987a1cd461f44a3983e0004610449d8342254224ac2f300ae0bea249ca8d01122a3a247c59512a5122e58483af161511665938b29026f254409b89530c2e255a228cb17133a2c62224cb43168a10e60b68950883b2cd41e58b3688172bd45798acb132e2b32005cab90016113c2468aef08162a9455a8ac5001612341368aef08162bc456c8adb15962b345608ab3091e2a8a205cae11536263454e400b892612542468ab7089e2aa42458a9908ea2a2c22c841d08721124228840b001637146e18a1a8017002c514440b881628da228c451148111262248a4e887310e452f441d883a29ba22cc45914f9125655c8ac889271234227826d15ba2b7c5658acd15722b1455a8aa7091f2a545468987151d10962128a43074e2912212c425148d123655583b91559113e136848b152d09b6246848f089e111c2128a6914d6298c52b8a5914a6291c1368a44891f122453c448d88ea2a1a245c48b0912116453d448b88ea2a22244ca71000629ca23aca7f075a2a0222cc41d089e29b220ec439083a297221cc44908722932224c451089228fa228c45108b2370c6e08a1888b3002c5134451881628d2227c41d088e296a20ec439083a292a21cc449087228f2224c449089e37046df8a16889f002c5124449881628ca223c41d084a292220ec439083a28ea21cc439088e36fc6de8a14888f002c5114439881628c2212c41d1472109421c8dbb1b72284221cc00b143d10962058a2c883b10742128dbd1b76284a212c00b14411076517840b929628aa005c9471439002600489d500150fce00489d300150fc600489d100150fbe00489cf00150f9600489c70015001e00489b1001500160028975000d0f2e0028973000d0ee60028971000d000e002896f000d0006000896d00050ebe000896b00050eb6000896900050e9e000896700050e8e4a6894912c10e864a5894712bd0e7e4a4894d12b90e664a3894b12b50e5e49f800a872b24ec0054393926a002a1bbc93300150dd646c800a86e7235c005437191aa002a1b7c85100150db6427800a86a3212c005434f8e8a001a190c743000d0c7e3a0800685db1cfc00342eb8e76001a171c70b00050b463848002856f1c0c00542b58e02002a159c627000d0ac63128006855f188c00342ad8c42001a155c61f000d0aa62fc8002854f17dc00142a58b3e001a148c59d000d0a0e2cd800685031664003427f8b2e001a13ec56f000509ee2b5800684f315a400342778ace001a13ac565000d09ce2b1800684e31584003426f8a82000a136c53d00050976003853b000909460038539000908360038537000907e60038535000907ce0038533000907c600385310009078e001852f00010766001852d0001067e001852b0001061e00185290001061600185270001060e0018525000105fe28d800882f7146400441778a2a00220bac5130011053e2768008829b123c004414b87e600220a4c2b70009051e15a8004828b0acc0024143856200120a0c2af000904fe1568004827b0aac002413b854e001209cc2a5000904861418000823f0a04000411d84fa000208dc2790011046613a8008822f09cc0044115829e0012081c14d000903b60a5800481d7052400240e9828e0012072c1450009034e0a18004819f050400240a3827e0012050c13d0009027e0908000813b047c000409b8236000204cc1190001025e0518004812b02840024093813e0012048c09d0009021e04d800480e30264002406f812e0012036c095000901ae049800480d30244002406780e20002031c06d00010186035800080bf01a4000405d80c6001202dc0610009016602f800480af0174002405580b60012029c0590009014602b800480530154002402780a60012012c0510009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x143445442cd858e0b3425c497b920223aa4bcc37f136e0e02405c0b9075a023c19981c9101525d6035809506f925ce1c1898b06f925c64a785bd13be158a11cc9550e02269411c451787860fcc23184f70a2d25be0c6899b031d02961dc80a4884f109c4ab46998d32254a34ac69512a51a5e34b89528d271a4c4a94705800e1c1249bc0010e19236e1f788da9107220c4ab487d90fa255a1f8c3f1126d25b643d8956910322044ab496b87e6145a06dc0db129d214e2de894e8d9b1b344aa46c98d9225522d0c3b90b41165641c8594898704dc261428580020a122b6c0030ad90f961f2885292d30ebc09143f587ca0fd2314c3cb0c51259e1d6807281ab03544a740df81be253a06bc0d7129d036606c894e81bb03744a7402b874e00aa0d3c1a712a10ae600282b8929b10a44ab44318862255a217c42f12ad10b6216895689230fbc24841a383462542032c00300c9186609b894d0c3117ee1d785fa927b0fcc49e49618012250211dc23b12a9166e2cd89548d970eb42b845238d962552289c6c712a913ae00485228913144c2758afd15fe2bd4579840b091213ac57e8af30bc22bd2244c94f020a2b845728ad115721222275c4eb12c2259c2758ab909122b4c55d84e9102e124c271844710fe135c528897b14a5259e2758acd15a22ae4244496195962b4455c848892bf206425f42d3859e0b4c1cc495d9002280c403495b90761d243c949598012140c291494b80b60e824a3c8a9140a228a43fc87f14c918ee31d8d8a928b18ec6c444eb89d62baa249c4931521205e40b8a9e928706d44a8493f918622a249dc03900ba0bd249ac0c303920cea499c8af1166188a466cd65119a359a497cc8f062e324219dc3ad0676202a353cbc70d4e2f2209fc2f3027e0bd2494cc050dfe300a3d0cc8f0f423242348c69112a5245e4a780d7131e0352487c2a10861026e04d8099093924361fd8909916e1f8a47cc59911b30cb41de836691af0304285823e835306a44a848d591fa23e44b248d1929e037c4bc80da8b87254c2c985c2918311f40ab845c914f18b431a839e8dff1bfc4a9489192aa0934380423592aa093411a81d583aa074c1cc45438b26172a27ec1610e01122e09682550315116631b8639073d10ae215895688a30e9c2a1444f8f761edc1cf441d87120e144b1426d900a282c400400b88a2224420e845908ea2c94245800b157209b456084fd08162b52005c4fd0816113c56c8aed00162c1a448c449169d11465b08b5f112211445a8489188ea2c8428f85290a2b11245a644758a2a22442758aed08ea113c56d4891960613ac5748ae116022bd44cc8af289d711d456b8ab90913109455e4475884a09b4561442589d622444538475091221fc21248a789262a4a448c817154121fe530855f14c5215e60880071825214662580051899213e62c876918b5213667d884919f9212e6ad846f1ab918ee6c389031b0913b66d383f31b5112366d780091b61113e1368ac7091a205c2278aa484db13b431d849304d918ee40b8aa288932d0c22489550c762d12252cc3f094a255c1518c3c907f175c1cf8759100120ae4a8847910461664413c133035a06a2411c951036201142cb481b8c42175c47448179536123c54e480f9912326c64e8c8f1922320c4de8c7a901701f403947f7865e0a2c1b341a591e223cc3e78620834325440d080a303491fce1d183b907411fae480865511e11f9635186a10add1f8e4548a0911491f862a485428fbf254c2c385cd054a1a5a3eecd3f086e35023edc32b06460e82254c03906560bd21a1c34309511f6604b809103fd1f5e48f88e88fa70584233818c8c6710e431989548f93173c14087bd8bb60e8a3d4c45f08c6258a2e0c5c1129d1e960ab87a3825606b40c8479d8a8a0e8401b80e0872b1d6c3b0839e856f0dbc15b839512c91e6605780b307311dd6201840107311186230846512c50a062e782810b951d8e04280d68e8f34fc4478d408e8b2554132874382a6166a3a0c431133e10aa39fc82d107225922fac7d1100117ce2f985f512c9175e3e885d68e7b1d3c1cf473b8d0e220a39bc7cf0e9e200a39ac7d110051cc64aa86f70cce1b3238ec6df0d911c6e3fb87f30745192e465864a8e1f2df45c9470b907620322f4c9530c2617a2384c5870d2d1b8e4ab86150dc51c1e4ed85d48e071cc41cf46239226188a2b9c5730bed1ace40f86b28e0308d44aa46e992a206ac4cf85968dc7255c49086dd90fa27fc44046cf8c561b0e30085fa8d8335bc1f78d708d6f207c35b46bf999e0e3466846bd995a32ea35dcd0707ca3422358cd910d611a6e34d89528d73255c397867e8d6f1d2430b46b58d9a2552359c749100919e633c8d9a8d6319e46cc46ad9112221c4b246879232243c4b2467f90fe255a11bc955046e26ac119467d8d421a6a2d1c5a30ba119ee48c86fb128119e66ca83f11b2d19de40f86168cbb143440f87490c2d192e45d874b1155191e338866f073d189e3a988048c3f1f3430f46258b521742311c91d12c91886336866b073d16ee2dd894e8c3f1f2c1cf41ab8356254230dc9530d3627e4349461790762012305c1cb0469181639a89568bff1c6c47f885e8bf308dc4aa4233846625522fbc7d10cda15c22f8c42d136e10ba2f5c9530cce17a649086908baf1f3c1cf44ef87e2) (ReplayFast.packedGroup 6 0x12460df8490954f0e8c2b28aa58e4e1fa2352c6a512c92a8e6638cd880eb01d44b34aa1985a0a3c6174a9f92aa09940b58232953b229c4524a9b8e66232c3ca4a999aca12146b3474592aa09343a24a978d460e8a54ac26712c52a4e5d28bba95231a8c34b42af90be0abc4334a8f85660ab434c4a8d8a9e176c2e04a8b916a2a0a544c5d90b121742543c58f0d952a164aa824504c2166a541ca4d0e31293e5278952950302c405a839894ff204c41086ac94fb231445788aa8e2f1c5c3864a7b88ce29e601d82f294ef02c405a8a2894eb138427388e894e7184c34c4a71891e023c2e547e785461f9c1bc4a6f918a22c44554a6d929e00d408980d894d7144c4f686cc8a97152c2284a6984b2091c3664a6782ba0e62391c7110e4624da532c3e3015a0eda36ec6dd12ad298e317862b073d15362a6845094c300bc3b14a5f8252297609a89689463253c0588a3094b70a0c15285d094b318ac361467d92a6184c33e4a57874615bc39487948e33219c43287190c0e0e8a176c86505da217a52ac713126d294e36b8a518c621b42527c5870d4606f634d89eb0d2d06de0db81bd0b312936445888d0745292e1fb8a49920223aa520c49f1481291e0d8803912dd29164c483649487133c520c90311d528fe31888b7115928f638a870c8ec7253c12a876294770a2c1424a39805e02d40aa802a946f0a7c1424a35899e01f41af4a338dee254a518c94f04aa01e406b4a2f8de61b4c3664a2d835a06c42cc4a2b82a60564289425f849a097c3664a2987fe0ff41cc4189831226840c54a27835a06c41d0477381820f8c1db476f8ede1dcc42f47418e82255a512c259048e1cc2484c6311211288e12a81290315288647f88ea82df00c40b7802a943f0b5416b8398943b1cb449b4a1b8ece200250cc6bf19b1285e4a780df130a036250ac94f021a26c604080da933f347c69a499d9a3e34c2296cd1519e614b24ccccd319c1265e6588cc4931f32c466049399926329a252c4a518fd24c66358c7e90af31ac642484f90ae213a494cbcd17c5234e5e68be88a4314845db487f97422eda428cba11779146628c8b9286570cac5b7484b96aa2dba3f9c32b16d114ae5aa8b688a37138c4948c9489c712944288c80894b1294271851b0a5630d2252c4a518d9138e39c84e3133e2fea39cc6cf133a2f92367c58513322f3a2c2c521132e2ee2290c521131e2e8a290c51910fe2e5228cc4490a422dfa224c32b0a322daa195c50f08922d5a191c32b0f4e1eb419187f28ae31f342bb83ad0cc2163c2b84573875a16142b946c1875e19bc367460f91a6183a306c9310c19187649c87388a6724e430e4425884a26c2249c42515ca124c4258afa8a1f1094287853315cd18ee360863a935b1b044d649a3934626b2509cd3b1a99284669e8d4a941734ec6a54a099a3634aa503cd1b1a51281667585309407333466e49fd999633724f9cccd19b5278e6658cda93bf32b465e49d59916327a4e9cc8d193d27466458ca0939f323465049cd8a4e31da251cbef0945272e5f884a2938f2f0c5ec49c5978a2f6a4e0cb9b1759002e0058b8a9377002c5c449b195ca143a212c9b1084a2afa4d8cabb15a512366cf848c8a533674246451f9b3e368a28acd9d1b4511d623a8b7289af11d45b8400b88ea002c5ba448989ae2d6223ac9b10a2a14a428f848908ea2c8a4d8c4d716b926be26b8b5a891b368424646799b2619e231dcd830c7526b66c0863a928b35fc4a249a59afa2512360cd590d81268e6ab86c090f7355443d484d9aa621ea40bcd51102d14c667c85308a5f33dc29746bb99ea1aec4268d008d771aec686492998fa21462528c688a4f30ec29345259872149228ecc370a39213e619851a894b14ac427885118621294620485190a2313a427c84f18b9128e60084a28a232ffc28844e997fa13a242bcbf909c514ae4cf852b10ae2fdc4948c0690af215c60a499f97c226765e58999976a265e5cf898f972221fe5bd852196ce14662248b528a1f2be4249444990961124290851916362bdc287444988922d1a425cae30a672aec567444794a6111a276ca51088d1236299848d09da36b2246c48d1b6914ce299884b09da36aa425c48d1b651b063608d6d1096358a360c6c11aed21ee43d8d6b1096358243dc6c11ae9205e40b8d691096357a40bc6c11ae514c6298884d1a0914c635d8d108a5f14bc4268d028a5f1aec687452d8a5a213467f452d8d76342a293c5270a5a1294624452d90a2315a293c84f18c914962928527094a311a293c85118a914964278c628a3b147429284a5188914964288c528a3b213c630451b8a3614742528c428a3b2144628451b909e317a251c4a30a3624a4607451b90ae3072288c5310a2224a4606451190ae306a274c52f09d224a460544e990ae3062271c52d09c624a460444e390ae305a26bc4d70a4e122458f851c89af11245a544938926149428d85111639124e2248b48888f13a440b849309c6111c26b887e8aa7154c01e894e8cbf180c32f85fa8e1b00043ac872f0e191a164aa816111211a0e4ab86850d0621ea039c3ad00f201ca487c95709c2243a4c6c6c712a91f861d387e08d870ebc3614941875a01ec199807282470ebc0b2813502450026004894093170eb42b845f7875a17da33dc0090cf5261e00489409303))) (q (q (ReplayFast.packedGroup 6 0xce460ec4cf098904f6213813d085d306e4a783c1129e02d45304c198f861f1c1cf4c178f8e1644365433f867e0a2c15d829c9673240459c4bd797ae2ec45dd4991847626441194405880a101c1bc4c1587f228da609c3990f3200aa3f2c7e5157e0e8a608c43b12c5303e3dc8819100530360948194981709340c642f785ee26cc17a4c09814e02a41cc493b827e24ec1d04c0796ba3492602c2a112e5300e23e849c917f1b6c45f893c98030a341d04bff91fe2fba5fec9b306c52fee4ab8479085d2fe621e888f12ad29760b38a5c97ef0f4440a836297e3199c49188f4936b0dfc4da837c930b0d9c4c2836097df0f3c042836297d31bdc3484be587a2200a5f1c467179d2f8644c800307412f6e32d890511e9279e43089e710cd2f66333892111e92f3e01d818a979b04d42134bcb920223d25e2c4b9106a1d7c41f497f92a2069c4bf81a8978704a412a81fc977b207c401474f8e9e295250dc80114361d943234afd95fa0e7a5dcc91f11e91ad635a86ff0b2d2ede1b1836700fa0a2c1cc47d98fb22ed60418362975b31ec64b8c990f42319c4984ba3924223a25d0c0d700e2036256ec9550a1a02dc56e4a45865e0a2c52287f68f7b17643de4b9f92a2166409981a9036e06e420e4b95831603940c64b93924206925c8c5cf13c2174a5c5c7491713207c4024b7f83fa03a41004b7d851a0bea5bdc127026225a25bac32f053e28ea5b9c14907412dc63ae89ae96df024c03881fa96d700cc5b4c15f03150416205850f020a2b824dfc55d0a990d761ae89bf06bd2c8e1988a05899e0d7a4d7c83b100123364a88133035a069a244c8cd16ca25445a88ac709122db45c0481796462812296cd13164614b2276c4ed102d1aee59186ba909f23344d746cf9542213a28ecaa10a39111e46684470d9e2fa2292caa10a49273655089cc89af233426b4b67919a1222195c447119a0caa23ac8cd08e9138e4668aa1088e138a252c447119a2a842524521919a111c2904585919a111c2c2451b888e2334550851b194d1fce22388cd0fe51ce646684470e712d8622388cd0d9e2f8a28cc8cd088e1462224c8cd088e1122287c8cd088e143a205c8cd088e102a4e0c00b1381268e27689a28c7713b431d49ad89da26b243dc4ed10f52136276884c9413344c5044a079a26281a297cb230a5d14c65918ced0a612d7e6898d1696bb344c68c4829905224f25adc7d110012d661cc8343053e0de202ac18b00aa06425abc16502d20e624cac955047626542e34b55915e22cc4b24b5392ae0e8c52687290cfd181618883f512c50a8e126816103150376151860481b703744bb80da8f7f1efc3e0839e969f11e409a849c969b2484476c8ff11d92d2e0a083a0934f068c4d381aa8647323c1918c90969300c406b4b47978e08545e44b45862a00dc17c4b4385860b241cc4b418cce248c4744b3f8cce254a57ac955049208e2579caf50bc22bca384ccaf0d7e1c2259eca4d0db92cee0968609040927b64aa866712aa1cc437b89ed0d8d2ce65268864966f351c6a487471a5e34ca59acd3f11323502189c447119a2d9428c431186220c4c4b14b33906a20324c1c94f01b2260c06e45478aae151c2284b31929e00ec1e78762964319e44d286b1164127c634989f10d212cbe2858512965b11644514b2b91762a72594c6a30b0e1a52593c0b70492142c11c4b25911e10fc4ab4b1987be0cb41bc4b17916a22aa54cc129040926ee38a885e801723344dd800b158e2d8a005c4d70015233658b812d163113b6466895715322542223c4ed007e111a591ccf107a233ba590cda509192c7e2c686ca963b2554055826515652c6e49088f0962b058423b845c9627255c1508b1188ee109a587c15f15f12c3613e85ca9133226444b83a287930f241e98962961705ac0b688a487b30f641db47df92a6161c3ef86910aba167a584c3d10782200a3a2c95501561d12583c48f0b260df2582c92111e92c0e424883707051216242847911552c0614c838712e5041657a810515e52bfe1e083b695fb1c4c42f4afb85420f7c1c1459d873e18542ce404b80962be6017802a84e7174413985ca91df248c4774af79246139c1c14a8d929e176c2a78a8d13bb27744294a9192a6161c5484af18bba177c4b24a8d951a253a577c3a30ab61f22576c5d90b0e1742575c02d008600aa574c47908b9262e2c6898a801324740044ae78e662212572c95502d6099411b429d853a0a12571c03300552b7e2c985ca8bcb1cbc1cf4075811601d22f1c5e50bc6259256ec955049a05842fc4adb884e10bc14c810307412b664a9892114e51a762c9869c9237246c00441c196ee07045bc47e5978e1aac5e447099966124e6618cd4884b254c2b787e50e11102e212840b09252b5e0408a2695ab000c2cc4ad385920b0c55a4ad198de320a324cb770c922de2567cd3f11323502564c0db00a6035a563cb77036a2de2562cd211a651abe35783a2958714542944ac1973a2e9255fcbc70d5e2f22087c10f07410aae34b82ab0d2100264678008957b00bc55a4abb853e109a55bc48512a12ad60e381c907312ace4aa824d02a617e22e1c9230b26170c15586968d4b123c1bc469f8d3e1a92554caa912ad29ce4a986a114e52ac601a83a0955f2bd45798aad821a044c1d04aab8bf60e7a554c29f0e81) (ReplayFast.packedGroup 6 0x19e4a7810100cd35461c5808d12f1353664787db1921352e2748bd117cd34f619783989a770cc45f94d2b9a5623a269ac03307311c263848c4e97e71664580837f011a0e82048c35f01220d9a274cbf309d11b3e5f986ce8a232fcc28849cb97e6272a251cbf30945138e5f984e2894b2fcc252451b97e6146a698c0b719dd34ae4fa88f29a5323dc5784d278742166414683649a4b207c4064293920623ca142c32f05260a1268fc3d10eba185a68dc8cb1155346605180a10321345e05b894e8d1f1a3434785d0817f02fc024802a95af0d9c1b1828d15ad131e26384cb19f1034e4ab82a1121e034c2134d0d851e219c4818d0c9a2b132c4b54067929e00d450b406380c6019c1bc406f870601bc1bc4d1389c2139c4784d11877a0cb41db44bf865a0cd425f45bf8f7216fa151c03b0545343e36c86d0869b07441a6808f00e52b065ea8bd70d4e2b02686c1cb0989342e481890103f934265fc8b25074119365bb864d16f11eb664787ad19212c465928b10899b13344b54be1800a0e8a588cbf917c1234603888d080ff01fc070447792ae2c4423b8d0781a610c2588cb1112ad34163b38cc49a0718542fd4d0188b225544a8824704712c1632a8b04994b33fc22088a897eb0cd44744bf397ea09645f9447588ea2d945b64ca3994a0cd46514cff956e232c4ab45ed920623fc1b145e78bce17b41d14cfd9206125c4784025804a064a5f2c3c117c928ce37f8a33046d33ee2c982728a73253c1cc8a810a710a5614a82848097058c0254917929e0f3c01d891693f721844fd886499f306cc0d7896299ef15e436549ef915627bc4514cf58a1a05ac11f4b6396a2212c5c08b83158e2d8c2954927924e2582679c9210caa240447a4cf192aa091c55a870099df175c4004ced8dee1742675c6ff0d2d294637b8a5099d3116437b86d099cf255412487990e01339601f845099c702140fe47e1830e1f82670c68b12d933764aa8249016e1c0266dc7bf1379335e1fc83fb15b5334e4218ade99a3080c4c48204999f166465e4ccd8f7231e2665c083074106fe4aa80c115c906e60dc81bf0b3133163e2883710011f8645387e09983091c3d24cbd86ca26241b34cbb8d7e32bc42b8c9d195632dc6638cd918d6301c69b8d47135a19e456186b1134a21ec6a18d331a42313c3848ca9192e24bc5d64cb589aa25aa658c849106e16644bc4cad8eca1d9c3104ca792aa1c044c9823a98f323fc5504a9d8dee144a483c8b715390fc648383f0938b27145d88bbe98eb240442f495d866a0cb44ae4c73902a1ee44064b878ece22925c2c24916bb072c11f439390be0e4c4314aa191d627e44794a09816e1b22503c27b04ee174a298c531141114762988a0689d313a428e44d789ae2e1223ac475170d28265ae8a088d772d7469345278d76334c67245258a4a2a842938c7898cb149463a4b5f8a4a31ca35dc6bb16bd14be674852e95b7030c632472595b6255a388c7250e2132860f18395051e24da64fc1cd17452cf659e8956992b196c31886d70da11ae639786b913d6220a5edc7b917b512ee25d895697df240c5f74bff92062ffa594cb2912a5012e054804a969f059c5a745c38b86254a608c6f30bba173a3f3c4e70fcd28be517895494bf19642bd86ca8aff054452f416f859605ba167c94f078215fa14ec2cf053916760f1859c86530124194433f87fa0cfa587c2c507f22dd2535c7c7150d1d3e3e7874e94bb34fc6a087dd182126464c88954947b0fec52e49a7934e254248dc0b3161d2106420891a885329ac4aa413b92ae04ec0a3842892931edc51e4439839a10e436282328e3f0a3c4a4871e9097213c4254c938dfe1bdc2cd4c8d865a0f7c15083808bef16442fb4c8b9032201a4d8c9b1129d32161968afa93e327c44a94c818ece1d941cf4c7f923e23ca63ec3f907f60e6263bc65b11d52d363108b4c98db0fdc4ab429d87f20a72635cce70a5d31a6026802a98cb03141cc45538aa2154c1794c63816e0382630c6030bf5317e124820098bb142c40049678186259a2cec19f030a19442ce4c5b817202f41cc4817902e281a62ccc6718dd0ca6054815515f10c9e193832912c5315e22485190e1e2b1c5b14c559032201a034c06900da0802468c94f00fe2342629c7670eca311a51fc8cb147d314666a8c4f96be338c35d4c4d8dbe148a449c8931a81070e5bb81c316f1312e0488097040101c603880930401275e4a7856913ae1702624c6f70da1311e3328663073d3116010801f155e2bcc4a74b37966e2132621c75d107620024fbc95504b2148e29189f70d9131063ae88008653323c1948c90987f1e2463d47118e2224da4dec715126d0c9e6488327191d0ba61748c8e9333323c4de8c908a5b266429647558eca116239ec7550e79300e4a8816b180530f64aa86f10daa1b3261dc83b0b9530e631b88a2986f20ec40c880c986b1ccc2b54c33832625f40c84c3198320e7c3b28800820b041455c840b15c22bcc0558acb0a1d04164a78acd1572041225dc8cb097530be2bb8653182d057e0ad815f0731036e06d894e985b182445b885e97f705141d049b792a62ec43538bbb17a110b64ab8479085a26dc5fd4c2b8186287a614c94f159a0412613cd471099209e4138950984b00d40d8819498471d9449b4c21929e00ec12a80d4983f)) (q (ReplayFast.packedGroup 6 0x262e310898a9b43210c2c985d09b3f072c64f895294a3199c5284d99841a36626cec02b0731366e4aa80c1153d09061308241047533de3328cf693ef091c4fb4d8993d636226cccd891b0d365e0e686670e02091c4aa44bb8976255a50ec395143933de2c88cf69b2b11646c54d9384ca235a6c8c84907c6361a50ec7151439363e38a8a1c964321ec5904d8d818a2ad26c5c8b50e9622b2422c84512c12cce3d78b329b1307e41288d769b0f2bb45774d8583f22bba561cc7b18e2203c6418967175a32dc561473f8e7e20326c1c3b9144d08360f9820d1aed36062bc898a9aff0bac3c84d7d84a208343de85d513b62bb2108cbc704222f226bdcc81106e20326bbc957149a220c36e87290c260e8a561ccc7195233646598ac29ae704a44b444bb925612ea65dc6130db932ae3ae8c36994715745c842439ae60e8a020c24312a900b60168040894b129449c47918f22276c3ca42438486098411d454b8aba152a62bc7a707452ebe4aa82430bf309842fc4b9b8f5e20d44044ac3998631ac66a8c07189e34dc6908d471a6626b46a1867910f62b0c4d2c9a50d612ae63d78837191519a63348ab918ad27664ec8ca319750c4e3348ab9062524e66518938888f2ae4334844693bf328c4ef46bd99461af2195cab90655129655c86690949148655c86690a41161655c86690b091fce55c87f28e732ae4334873896c32ae43348b608a332ae4334851888172ae4205470f8cd21c3a4e0c6691381002e334800b17362eba33cc9d90cf11ac64ec86b09953328c6544b998cd22e625cbc669172d259e6518caa80ef022c03b89669aeb11644564b338eba2cca6b9c72914ae276c3c84d718e0e17426b7c8431ad715743c64d0b92a206b40ca4041808200aa54bc6a1152d329601980be966720645994b9f90862a24577451b878a29ea271c66919462ae42718939171e146a590c9d9135a2c82101c12b186603b41014b459a120ee444c4a79920602141ae4a4180760352510c12d10c11d965e98b9d10fd0f560428d0a823f223c09689fa813b0cc45fa409b84560274057809b023e1e642e28b74824722dc31888a4824311bc0c6411f8252048c4a8409d816602bc115821d045e28a46b5809d016602bc5148121023a047c3e8867111d628844818085079e0d7a08fc11d023e000405980af145235ac04d8227046208bc22c876500761d4c08f811d00021d9c323853d079e2d14179846f194a0004323811d02420f54102808506be05dc5208b9f19291d965eb88a508de0f3c53c409d8f320ebc04e8765010a342c5e78d6f11492f3e23788b7179d1d963b387650bae191c47580851a152fbe684894c8a7b1ee451043d589ce33f4042835c813702dc10e822f1076026c6b58b710eba24243e887cf100a11641ea8bd70fc611bc01d818b013a1e6408f853c813702dc41d809b043a08bc5b8875d066a1ee43e887cf100a11644a883d5156e35cc23788b5116e00ec6058b95145a06c456b8bef1ae229143cc83af026a0e7c2ae84510b6e035404083590e4a0bc43ed85809ae702dc1138b710fa21f3c4a8845910761d74402809b043a22946b98799016e2dc43e787d108b21d7458788a49ae70f541d78b4f073e157c228803d0b6e021406a4d318c0631d255bcab708f2228a658c83b11a71d74402410d91a613a204dc0b701360cd462140cb920231da04dc0b71ae608bc11389510136032c06380ab06ca0a2c3cc83af026a043455b847910761d7469886391145043659d849d0abe209c693806b021a254c6588b909ae71ee46214d71967e344a6b7c6c50c72175c4754d6d88de21926b4c55f093926e64dc82f0992b0cd43dc836497af22d445240c9853e0df204dc22f01922f5c04d8227167632542cc4d678dee193c5294c9581da033c0d44b3b804e016437440c9921203221b8c09500b62fea04dc0c9013622dc31887e2840b0fa4275409b8eba0324063883b015602dc3188bd7116e08ac10e8b3b044e201445689530dee199c64a86d1040a317c48184cf11e2219448e891306e20adc2e7855f01362c3c3cc4bd788f22542092c58d1ac1032604a8227043a08bc0648d6d024a009c02c86e8824b35a42cc40c9845e0874113822b019202541c38bd707422e54092846f08ce1e645ba87691ace22aa6b6c0cb019211bc45a818b172a063449d809d023e1e626b5c3fb07f21e626b4c951104e1d742424d67956e209a5ebc02700b21ba2098c10301d6064a092c131024a25a25c7c99918f527664a989d912ae36344968d8e93b336342738d8e83732f045eb41b7836e06e420e45698ad227642b14215891e02342ea4211842a08441d04b8d82b22542334cb8d171e07360e689550cd2254a342c9550a1a1a126b2c039062a0bda6b1cc071a6d35863ac875f073d19d6307867494cf058c5334d5f92521b3a296c98f0a5930a64a78081079e036a49bc39f183224da224cab915c22bcc224450f9572143c6144d5d96be321a3a8c7510eae0e7a6adc6570cb20e7a105c53504160c42287caf30a1d35662c987e893672b6c1ef8d108fb30cc426780830fb20e2c4d983609aaf142c66e4bcd92ae28a41508bcc9aab28a409145fb8c6e17ea500c67f140222026a9c12d10bd0c964aa824712aa072c27e4107820e0c941fa49d78b8215a44eb803f04b2062a5b4c02f16d1) (ReplayFast.packedGroup 6 0xf5a2a1c6f70a85394e28480ab1ca5004e4ab84e1002539561ef83b69ca705ac1328b849aeb196c36b86c897a31d2c45a8d7493a31b6436447ad9ba21d923d3cc7b13aa27446478c910f5a321c3d38b5f0fca2f442884e1988de22aa51bca37073127ae287857b159919fe44189eb0cfd18464a9892b1c3117f630885fd1555394645a874b1155393e2f080e09c9b11646f640d980760f1406c41bd837a254a725c5930d2d392637b8d869c8f2ad467a4e4580c208fa721c667124223c2720cc9b12cd38fe3a58b169c7b357c353820a9c7311bc42f45218416148471c4e3b8f42319a71cc6a71abd10e60608265087138de12a8be28ca7255428582470ca538d614c82b89c671f9400182108a3f161c34d448d8a3e1232718c6d90da10eee1dd83d89c5f210c5004df3821a37cc2234e2d8a22149252bc56f14ae156c2c0452f99aa14ba701c0ab1c0538ae6328c869c5300d44b74e278d5a259445e88629c4b20f449349e593ca1a6a711c15d1ae5388647f8bd89c3f180c4fd499392aa058419289931c0d38765ca83a08a370b1c28d4d8991fe2f62294c95712422d4c37b820d1b0d145628a852896a7255c6c48b52824b049461d4df98396091c62d8df89c3726dc5f34e03849a054c6fc4dc3881614aa6c9cc9b1705355e7018cb29aab00ec1e280d691af075446b4663899e021410045fb8cc617f430885fa99b7193c6874cd982a6381a31dc1531b2513b66918d331a92213431d851f091a370c2768d45133b34744ce402d805a0e62664c25503ee2f8a65cccc919b132de06e87408d63350c358420b973a2ec43674209841608241884a1d8c6e287422c4bed9a7e2c446a04bcd924623d25ccc7991572253a56bc3cf15ad004e009800f1799262e0ec8183131529460e980131aa9277e0c381e319b51d3636f8a508a971d342a549cb92aa072c6ab452593961492251c4a30a4927364e589cc8cf3128c4e6451f8cf2147a28ac6790a29259e4b389de972f259c65c4b8392ce32da26bc4d7173111d623a8b988a232fb4288492d97062e5a273c4e712ae24b44a949b3857a26ca6facdf512a913ce27989549b4b142c6d246c78d8e2552702c4f312a9363e3dc8caa8f631ec46c747e183061f82650c1d919411ae635c89568dd709643754673839a19ca2bdce0512a915a63dd857a878711b41e1434d8ad2253a053c0a706990a1614482848be317c44ab4b4f969e254252cc6630c2a2962260c12d0981386630a8be89c2f02dc37b86cc97d3254c2c98be8994b0b246524e1582a2288a709c6f7173d2d860aa815107311b3e5b086ce994b05546524e118dc21b543564e0f8eba228a706c64f0da1382e0968c328d2b2f4408644e9825a07f2223c44709d119464a986150ca21a5254dc835153535be3998d6e9403164c4ab892b15da17441398a4d1402220c309872b0f793826137839e988320d46204e0792aa091c0e5823a9af71c3c4284977903235ea249c4930a5d019e0338598831f06444bb818e9953123c2e8448989122e5a5b1cb63172d326664c8ca89c0b1bdc2794e0398de379a268c0dd09a137666ec8382917322e437388289c032d0c5714dff853225ca6fec3e301fa0de24a2c753162d1ac631d84ed0cf2251428f86b1091937ee37986cc9bf3099411f4df78446144a6fac64f1539297e2c68a5e8c7f293c53983a28c1b183431f4df38d4e2eca6f8c193025a217a2cdc9551322166c05981d48f231ca43c846699596253c5a88ae115e619a26f7c95711161ca44414b5384ba07e41288b529bdb1d7445146c78dee1b1a129c1af04a534de35d8d369b5719446d54c57991e32443d68c569bd7156c5c84de992a22d9456385849ba32d444a88b65158e37425d6c9550f3222424cccca913322eb26f3cc83192d379637b8de3816e144a6f0ccff0e962c5a6e5c3e31b95377e196841d12f1181603586049aff0cb420e838286430c846bf465392aa072c1ff83fd0ca52fae5f585108e0f34fc6848d4089e7193c36c86cc899b361c3de8706878713cc1e184cc9bbb116462386f70a25376e22c88a89bb301bc5fdc05d17f52e065c08b969baf11bc4544a37968628da6eac30f16f9374e55a8d7289931324262492992521b3a329cadb0e0115ee2bd8652992f325c65443f58076302a18cc31907e93746295870e9b9f073c0e883988ca7194c58f4dcd861e0ae26e5c08f06f136be3a58dae9337199c28946298c26223430386a10c5107fe0ff899b0401372656d8dc7825236ea6e2c70f174d21fe387887e9afb161c6be4dc3928a1ac26e0cc71190536fe6618dbd992e32a46594dbb848e054c6194db988da258a6dbc211000a1f92494cbb112a62b2c4a78ae112fa2bcc5b089290d4e2e723b2cba7176226dc5dd87649b6b34cc6598d211b67330c6284db191fe23d25f3cbe709d12dce1c1806f16e525f6565894f15c22bcc29044cd84ae133248ac2fb12fa0be2440c8b312ae2d54356891511011ce639c86ce9b27091c0e58d929b5f232c58b4dad9a7e2d146a0425384a606326d5c61518c102a602480a902dd36a61cf810f8aba1142084c109021d2c164828b04805700c401543d784b60f5c2664815902a1d4c406458f873e163c52f4939926224e26d3c0b7188536961a283c50ee51e463d3879098ef241463b4da3995a33126b7c3951add)))) (q (q (q (ReplayFast.packedGroup 6 0x2ad42e34d05826e300a5e8cbd11a09313e62786bf19a92f463e2883517a21d7c4064bd18ebe1ccc41a8eed12a22f444aa850d103e253c05b891f0f8a05ac73989cb11d13bb668d88cb0eda228c13787969d9312dc4744bd1830e060c5e84db190463b223d8c9231b611d6e3ad87b09b631ecc6d84eeb845608741004ee9920623d2754c1370d213a2606680d106bd2d761238b5c8bd70e044a9848f0dee17aa741c55f1199067e0f1819f025a2aaa723caeb073131de3df8c769bf3187c3eb45838dee254a2bac5750b061b2a5bcc15715d12dde55f89529353096436c87008c7b0f8c68844d789ae2ddc23a8b6716a226a45bc44e992a2056431e435586aa13a24dec75513792ece05b8e4683831bdc0e0454d8e7a153251bcbb3088d0d0e1a18a3692ef054c6fc47af8f5e25da674c66719d1389622c8e8898d3004463445198a323a0a6c4c7b91b112f363e28bcc9adf060c6b74d759aea255206cc0d9129d27464e8895488c70afc2314e1988ce38626aacd55129d375e37d8e2499b71bdc66d4b9995b62e6267bc4671bad283e4788a0f11d527963e88ea891fb254c4f286988a47148c4aa48b991fa22e23dac7b519ed29460078a5098471f3c6114ee781060d82511c03b144526f631c84590c6e113c4de4ee5851a0e1c65e467b907a232433d4ee39742289a5acc48f16b13b8601e80d69b17232c6c54edf920624040428bc297a3232c5e84edd9242206a28bc24b0a2d34a647d8d289a8709cc1d144e9851e0d4c274885e9643350c6bc8b209db7119465a4ed9810a214c1af4e098552382276bc28f06bd169e2d385ce8b131ef41d185890ba53b5632d890111e13b4e01f82f496fb0a345be8ed1828a32f250bc94f0076285a767c16b0a1a335c5744ecd85160d7a54ec95508b2199c54e4ecb808e165a411c95104ca208a764c95508b21bdc2894ac39af22b0a4cdc55f042525ae4cd895489ef13dc4b54bb581fe26c2012ca27074200942cb439b89a60e6c5da4e478492391a14ec28b053935be4658d6e9be7119c17b4829929e20a46f94ec7899e0ce41af4d5b92aa1b646ad86c89d8b232c4f74029835200a424e4ec3907609b24d0c9a103453b060418ebf87160d8a07bcbe901ea03dc09b849c9d7b119c1fa4ebb81222fec1b34eb98c1224041764eb78f8a2d0254fc95503aa316c54f4eb5866a1ee465e49af935e152441f49af935e35843e78da89d670f3c01b8d269d63182448088649d5f1f1c6204ead865e0a2c1b2497191961d744f748539206133c478456392e2158c429808907a20d7a755c84907c62012683cd07084d1fd60e584cf16fd1fbe3f787f512c93aa63368b1e951b253c40f8a8c852b195449088f0850f0a1c14a4e839d062f9a4d7cd61135d2f2e32d8bca8143028407289a69d4f2b242cc4e8d851e0d72645c0831d1a07fa534c7b9191519be28489550a0e12c424d8a690a12255475386710cde3202753c50911421b1c4a94a6994d2199c4a94a6988ce20ec136880512a2055c5348a4713da254a534c955180229a437b895298030f442cc836106ce020c6004ea5861e20ec40283d116f938a671483a099c70954671497f92a2289c1d0813312fd285e4a78b95142d3a8e5b88ea18c6e18e42eb4a178a8a285a74fc39f0bae1c3274ec7b912bd021e0438e8c81b7253c0d68a270a8a020406d42d3945a2b5a025c2d300953a6e30185d69d33175c6794e97920223d2742c957035a06c451382991d093a564808e9487df0fbc4b24e958f8a2ee22cac6f90b2929a62148a690f453a4e4a783cf17410da60418c4b06d11d0e4aa824d0e8539be1cc85c518d32d5c6344bf78ea62e24402894f01022fda5fec95102a639ba1b0cbfd06c13a3604b8bfd1d19396e427895116ca2db472d4bc1974a254c5e08ac097131d4c5c44a41929e09345204e91803e0064046859906fd3a3e41a875d0e661e32746c097010e0d822a6c54d073d3a2e197829f12e53a261ca8da88bfb06142fe4e8787be0a840374e8596e61d02741c50f109e2db45c087649d0322dc45245c392a61bdc2e14ced95e233b273fc1b1006a37c26f9caf110a51eb63d68510976716146f946cf97661b3a52ac72f14a939f62eb88ea8383193c51541bb96ee2de44a881c103752e8e3338ba29cf7199c4744e798f8a1f5a73bc599130939d645388ac9ce7073457a491789f614144b1470f929e021412a8916888f143c4278b6d170214ac3878765173a2ec42234d4588ce2c524cec1cd039610a243dc87b133a3512533ca6708ce117206fc07901bd235e13288d684271bfc1094e0d8dee383228bc4d50a2d29c637b86671cd5250653889409c43253c12a8d5489e31ee471043d78d7a278a18ac4f107ad08261878315041139c613584ea9cdf33e40d4404b80960e6254ac2611529082610782089cdb164c4a94e6b8dbe1b42734c16b0a1a11720ddc1bb074104e60a181389ccf22dc42f4e65821604441d0413982722532731c48f06760e626dfcc4f1b7e3352730c0eb03f5397e1d08535008e0c322c7c5410b1d084e09b849c841f084c10783a09cbb073c2bf4e5b958e2e02069c95709c2034a72cc9570f121e0c33f4893912634fa0e8c1d100e51a4e2af8b9085670ab41598692947f1d7451f4e5782220192352c6a51183157c02785ca88c7119c46043d788c6) (ReplayFast.packedGroup 6 0x89c10e8cdf020a1d74427826d1002201423a8caf066a0f4400586bf0eaa319c2fa87cf08b21e5c4ab8d2f01362adc4a78acb1e1e00943ae88010f2e255c32d809b129e17d43e784590b0638c2012cb9d1dca2ea44e286c116a22d8c75d8ac717822e944e68025045615fc3ae8459156e08bc4a98c5b0cce29141c58db0804b2b8433483730eca2bcc428813716ca144451b895317622d7c3338ce90dee1e9c2d485b315da1af42e78da913c615742ad819f102e2cd40128a0b168e1f6439c8ac286e7204c3ae849d0052157c4a98c0106e63044333862310a51b063ae880510020cd413689570136253c2fa87cf08b22adc11782270dbe1fc404d894f026e1b044d747f18be206040d48029020633bc323895318021b0c368868d10a51e5e3ae85f510021f3c22c826d100a08bc51f88cb19ee1e5619a8ebb148e300448184cf1c86254a3aacb8b129e026c4ab8d8b1d45049637b81248e4f222c4468d868a87156c3cb405180a2254a1a7c03b08de26e219ec03903620632074c0e901da064218fca2113ce219c237818881ef3c4c4a840518eaa08ac33389230a86030470980b7129e089c117884301ee264c2af86e912a21bdc2c98ea9093a11e418f833d0aba2fa4061821d0f6238fc3e687cb0c3e38246ed83af1686343c1b48adb10a60a2c028431f8dee36842ee85931062210c39387e90fe20c7c1a780090f2a2d544a188da8eab31043e2454392ae1d544918227045e199c41b80f70e66220a07bcbe9026e33fc78680f70a851e566948bf08eab255c49186671e36222c3ca80c10156253c4ab89230cce1f147878ee9106e201c40987550de21be4356475581821f1440388010cce3a5449187551192261a3aac0ab129e204c491866714fe384436887550b22305c34b80890d523baa3cac6f70b261a5c152c5930dee0a9213bc2770f29384e78d80b70182384c4a74d438db233a20fcc25103f22a2a152ce6d106e0a946a142ab92a61bdc2c982aa9e3f184c78ec957111a21f278cc951009e3c6278dc9530b261bdc49182ab0ccd3c664a881351e27120c24e4113822603524dcc9b91e251a7637b869c9e2f157c09b8c029d77008c00f812b144e36ea1b4c46f116e1e8a0a2c1b11b7501461de8cbd122a05141b48ebb074201443744f1588b2383a043cc4b0106021c0524ec988de22dc523430f861e3b2249fcb55127d3c4e237803b05e53c4604284cf1d993c3e45986e1104223ec49e48318bbe20c42e84f0d8abe33fc24e49e990ce27a44314a0d900a28344014f0b8c6e36aa784c49d1e0f157c2e74845851a245237dc9250df623244224f0599f230ca781cac7088d3c061ca81729c1f232c7074cfd89ce33f277fc75d02e539ae3188e6a9dfb1d7477e49a78b320d8223dc9510b3200a4022847b036e269a77ecea302e53bee53189ae977b175c5de4ef98abe2d3a2a5c6390a952a1e3e68a869def0d2c5fa4ef592a206c47654ef392a6199c5f44a6b8aee29aa75fc7490c2d1bce37986d09b071d747614555851e219a2a7c54f0aaa0e8c6c18df09c0f119c15f8d649b6336c44bf471d92aa18c438e4c0b81023afa558c3a1144e00d4605418f8502173c13d83a2822f19bc3dc88e311ca239c3e787d1066a214c042836306ba0e141c4828f114e095422c889d171a255470389511aa6072c1338a2d022e063a103c2550f462ac4605411788c211a408b8d53040d3bc63a98bd69ddb0b4c0c64abb9576255a079cb4f105603bc079897890c30a3c52688609db71f443e78a6293d727ac6e84ed388ce06b44b74ec9851a0be2753c40b0a1e2b840548aca9d3728b461943738f1a0dcc3c9473d8e7a20121e9c3d31db529ce2ae8e9a9327210c2a1469992aa14244c9416382c60b2c57142838d320a0c34847ed90760a022c5c2ad155510962c587ed0fd1090e5278a73084a090a634c0b3006231a2736c593106e1bdc2e84b2783962c9a624c667189139a63e787d10bae229c5c34e378f8a27d233fc67f12ad24de1cf872d126d30a64a780ff185137be4ab88cb1bdd345e14c838706f9334e0ab8e3698ff20ec3a48d24986b187c5f847f5810a1fd25e8c4e106622c025e2c33111d5283e4808a0e86530b5c1944adf858e39a24acc3ed12b11f5e233855916f11e7e238847b12c51e5e3cf85808a933a9c1b1431788ce00ec09f42fb9206126c47842cf868a2fd2166c609116e0bb210ccd17059d07564aa815f1121027e3e288350ebe027c40641ab8dfe39b42e541818ebe15246b48450813f2f443af809f02e60b341e88733106a232c45684690aba3b4a0b9c8cb1145027e0c28183178a0f445e8875f0e6620d43e283a704de18e44aa8c3503aa20d43998bd1030a060c5e2863912aa09bc61a83d10ebe247c3e2850d02e6232c3c6879712a20c5c231846705ea0bec764811d1dda334c63f818104322b6c04f81aa83ab25c468d88cb08de25443c68797171a0c5c25482f505f600ec4a7881905162b7c0e681d50fad2b7e7768adf0672091c3d184cf18012b7e48f87c51cf223cc42a888512a61a2c56f4c7f98fe08ca61ac2bd18693bbe1968ec09da71e343cb8451062e3b4a596c18703060c2e4658b2c835706a418581aa9ddb03045c6818703061164123823c9d9307347644cd3932a31fe37f8cd312a527d648f8c7f13ea23a2739c9550492)) (q (ReplayFast.packedGroup 6 0xe74469875d1002119c51f879481f31bc436840f586622fd2050c0a101e603d431b8e0e81eb03cc4a980a114b20ebc08b894f0cce24844a88025043a1ca44ff86370bf633dc72483f91982030462d8e9d1dee250c46940a1822e253c4a9866701e6254401280a101821bdc39489ff0e5e361c29485e90b1a0dcc16384671d9d03c65318a708143045c4a7895301e62544012822f04560874050890111ee240c2788667124203d448188e31002201c16883d106ba02243b380f081eb1e444748bf505c61f4410184590cf633a464086d5100a204c6008b5507f22292078c98b073d028608b894f12a603cc490866711ea1f4419a802505c623c44a880dd00a208c4117822b044e08744ff8efd1df60fe409280f501e203e41c08599145a028461941258a520fdc1cb41178826254c05586f701e602dc278809b0cce2484012872913fe1cbc10681251dfa17d4400880519de1f7c19a83d10aba0e8c3e48b9111e209e408b8da888270ebc3cc895301e60cbc278866712420f3c76c44118662133c1b043f9836200e43e9439d9c9a1d742fa437388b23c020c0c0af0f3215641458a7a821b133c75d8ec9180103ce113822f00a200941b9895312a2255c23c809b129e34bc68e8231073a337c37986b3161e03cc04d894f004a0fe404d894f045e089c62d83af026a18c43ae818119dd03ce3ae880510020b8c19a810d01e6316a086cc6716ca135c0058acb0a1e396c5d589c51ba22e9c0dc89cd08ce254423c8827158e2d44657894f197e2b8437b876515da14444338b5f166a2ec44be841308220432209cc6f101e32245c189cf198e1af450188171416291c6338c6f19122bcc6db8c01099e35e44d784468823291c6db43f994e218ac3178cef024b1df4092439d92a20dcc4ab8cd704620e744a8837312ae335c117822b185604d46b9439d88ce2de21b9c37312a20fe44ab822b0afe0e721fcc95712a6026c1178227129e1d744c3437392a6255c04d894f045e089c209875d00a2255c04d894f0182030c0628a29004a08bc11386f70cce002453e837314fa1bdc00487770ef222ac45985a886e70dcc1fc8785172216a469486e111d60b8c67443738dee0dcc53e8009065a199c4a8878f0abe1ba451683ab0821104e4ab875d130d0fe62c687850b9500964a9866712a2014420989570136253c012822f044e1bdc1fc80c50186030466b8a29065a0eac787875d001229f42d4855f0dd228b4208c4190822103c1c144198832344c20a8d291e11106624e8419070516a637b86671822173c2ef8d290c4623c21b9c95109063bd44138599190a323420a848f06e50fe620989570136253c11782271372014420989570136253c44586f30dee2544012822f044e27241fd83f90886209c62d875d0bea201440083350f9e33a431285a9091e173c5238c010abe1664481849d0bd610641be49b98eba261a4d7c6d919d226262bb89e4930f1bcc33389510bea20144008813066a1f3c22c8ce9156e229436a882712663b244a1c8531801222e20989570136253c37b86671cd5220e0918c531cd5219e0f98d848ff32d944a88b511e051fc633388f08fb324843f547c9920602141af47a78d0e25943cbc8f711e91e465d18a5914e218bc2eb4755879a32d2379c7b918a91b7e526867e8d83232c3ae88aa8d4b1d4c58b441392a21e5c209888b016e253c44680c11c92254a20dc8ff0f72106a209c4130d4a232c44246a59242254a334c599051a373220dca1b11e9104e4a88797004a19a4465813700a208bc11380c50186030420981370836254a209c9530cfe185437b841314521b0424e8ba30d4a0e52360c78d0abe1274209867f12a51a962af8b0c88370f7c4a8832d0cfe1bdc20d86a501ed19a601284e7082e232c4414447973a319c39c844718e22762012c02512a117ae59f8d12872f138460e417d825a218a012c17d0cd205f41e88051004a17ac118822f08c61b0419a87f90fa21f3c772812308b23aec45288a3116622bc7648c010b320e844c486df09ce0e5c4a989b51226123c035808d19da308236fc8530cce254a360c17d0eba2002334c75d100917ae3dc88071032253c04d895709e2254a2d9c6d30de5108678f895686e7230407b41498292397a0bec17d016e253c3ae8819101a1ee20bec17d004a0af406080b700a208bc115821d065a0a6c56d832d129e0f7c1b982a1052e254c4ab83af0dee2484576812912d230cc09b8a271e3a21f44458a4d0f92155c2eb8ba319e61f621b9c42106e604dc04c8e9b0bd510864ab813506e704a44b4429b853628ea0bec0b7129e1d344a940258456009406080b7129e08bc113837302fa33fc46588c5119e3c344ab8d7315b62aec4a98b3f074a344a0bec025045605f44ab8373045e35cc1ce43a59a522e421cec0c3018a041456d417d82fa254a0cfc32d077a3b920bec3730456009406080b7129e08bc294817d0ed22dd46b98ada82fb009406080b7129e1bdc576822b00a2067c30985831b0e00143338921059e14a41b980c3018a08bc113878d1c321e442af86e9093a289c210841f00de0e941ce82f502fa25a456d80170209160e3a58a5686e704dc01280c1016e253c1b988cb033e254a1b9c025018603144ab8135020a2b6a0cfc9210dee1c9c442410585160d0a012c051197e3474118822f0456) (ReplayFast.packedGroup 6 0xc4e189885090970c4c5d3450f8a1e212a427c50f109d102e205884a820b0054082493782a62ac23eccd61126d17f633585fc8ad71dd43ec41678e5215aa097c167025d1e463e28790917f1ee458247c9939e25520aec15d13b91e563ca89548f8323fc3e447ad976a253a134c26912b11d9648588be87a7096c1e941ab84ca06aa160c2c118d11a9e3358d028bab1f0451a45c193ce254220ac6ff091e03f42ea43cd8b82253a127c3cd049d0a5e14b84148bff163433286ca8aef06146b742a39076009205fc0bf16ca135c4a886a718ce0a8c5ef89531762271c2518beb1582396c205850f15c22b340df86b685470a8c6b38952866f204431342a38aee1eb45b284d709122eac5df89b712a202fc0ab85770c7218dc44e89eb08ce0a8c096803b09121a9c63387651ba2385466481f50a1e3a9c2ff8c75159a0a3c5de83cf066d26de1688e2c866f0cdc1af48eb8bae31fa05fc6a718ce02fc47589b711d61a9c63386310fc126de4f58ef10c6e18e459885d71b4d17d63a985f491d72d9426b80bf159a143c72d8bab177e2f7c25182d117d502fe05f865512a502fe05f86a71de2319a3d6cb6509ae12245d58bbf12a60b4460887ad0a4902fe05f89510d4e319c0ac85770c6e18e44db8bbd13d6254c31d8901141e3b544758e4309ce0cd44ab83e316023784748811693d72d9426b8489177e2f742518beb12a627ac5ea4bbd8ea62ef24dbc0bf16ca135c2448bbf15c2102c6e88bd5174e14944db85108aef2d9426b848917562efc5ef84a305a22faa05fcb6509ae314c3188bdf190e1a9c6338c530c6a18b4319863118aa25544a880ab04ca02fc4a98e730002229c2bb89e4990f2b842058e5b177e2eac25182d117d531563a9881f0bae200a629c6a718ce1d4c3538bd718cd1df64e2877c989b2fac251477d8efa128a3f0c8bb0ea622920b4c7610fc102fe0188169059202fa615c8c511593076205884e9823143c66d8acc97ab2eac5d381b88fc315743f04b6d87ee2de2353cb6d12a50b464a98bb10d4e0b4207fc0ff010203825b6cbd516ce11d44a88b65158e2db45c08bbf139a2ec45604bbf80162eac4e24ac197562efc5604bd598222d445ea884f08ea002c72d8bab138a27345e089531ace2e72608cbd5109e11d40058bdf0cf2271472d8baa85370cbc14d47d998fa1f644ab4be98a8a03825eac50f159a2d445b284d717aa1d344a94bd597be271c33c4bc392aa1bdc70249c79762254c00589c7138a1a9c5ce8ba8827304ec09c82f09767096412686c88a730b2429c4b9b8e6220cc315460b92aa091c3054b8b91962c5a26cc24d1aa9132626c84c88d9f1614367453987820b0c01d853895cf02142678b4890b321645734b63810a3b7c39583989693073c5e146cf9c7a1b3a59fc3cf12020d7c1478c2c8d2f22d463a4291810a2f0a13fc27f05221a5a593c04909392c361968ee495db20744024ac39b1231b4666412f824e04bc2018968956f0a342338e1c81f3193c36980f884ef09dc3c64a7b92a6193c37b8a4e94f31ea417a4a71958e25424ccc999192d29563a487cf14a924c6267866f07ee1312275cc9719322e3c498447f88fe13aa531c97501a9295e4b98dce8e570f3c76646df8e561b7a138c94f0b8209c42e94a3b848e1f4a51bc399006639ba4ecc9550c62276251ac66d1b01236e4958d5889ef221c46d426b84d6377a1dfc08b06f9095e26a8257077e13da510c955188e1b1a50dc2c70a0e1172501c94f010a0f3c1248b4893ff0fdc28489d293cf055c011801f003611e44bf49dd880635ca4eccc4d12a9274e0e58396939f143466e49c9924626e631088e88b8327742e048b1918622c4456493f8daa24fc31546ab8d56254a1cbc331072d268667f84791145261e1e883bd196126164d0849c92fb1d7468d4973879e3c424a1c101006a0382469cb2712a9222e55a807290cf248c725480f84ca2eca3cac153047906fe4aa850d037d01fe07f807e827f00ec23383c5058e04fa3c8c33507160e023c7c38112e6123c27386908efb2f045f546df8dbe255a3bcc18703063c523bbc83b16b51cee40f87348aeb1f442ba46f38c42254a359c903099e390a33dc83b004919a62cc8ee7074118ae36a86e112c917ee4ab86ad0e75093e12784f508da34521a0c341146917ae1ff8e5c8bd3273c4e98b8f190d16f62708d3a85130a242de452b8a1e14aa2dec023003a39da0edc1db03c2062a2d4c0dd0cfd14a60f081db0311111e5b68b80885710744c24293810a080433182928837255c1d0859905320d9c0a18740883300a439281a8882b008c00e86688827253c3de85bc881f1adc566439d879e02821bfc7490e150d3e14f842a8027255c241801285c720645cd42d1977e2f5213cca0d100e1f1c640422f916a0d3a113cc7b0f42379a10ec83b004904964628622812f01b404b837e822f208c4bf40f3881e105424e40c38bf60e8a050c8ff14f10096012822f12a203cc4a9892113fe1cbc08b80c3004a03cc39789ff0e5202844a98667023a049405b80c115b6253c7248529075e1bdc2f48cd70b1a0dca092c02501e61cbc4ff895312422544117841b073a234c51f875d08861e5440040c3804a03cc39789ff0e52254c3338951046208ac06180b70182253c72485290dee17a42fd858d0afe1f5c1b941178836))) (q (q (ReplayFast.packedGroup 6 0x254c0618d150abe157432d894f0dee097c1b784790782240476a84e713b6032c3e787d10bae11643018c61131a379409b88bd093a06c4132868f142a289c09f829910de27ea1b7c65b129e032c3ae87cf0fa2175c22c8c9d075e1a0c6f2853908de00ec57c853e81b7030c4a9855d13b603e44a980c31d6e3b5427386f70b1e255c2af865b129e032c7518759066a263458080db1c0503e632d8ed5123a244c37b80cb1d4632c43ae85d70da203e432f868f06de0adc5aa8c2a8b1f248476a453b97c206ea296c1cf0a6e295a294ca5919dd147e65786bf0a590ece40e87648447123c1d940c38186253c01d8223147e232c3ae8e190a51106e69f8d4111262cd444a85e287670cc42cc89b486b71a8c28f422b9816106a111c9570186157c3ae855b04460d6c4ab8d3b1d45088e4a783cf007607344d08bb3125a261409b813312a61bdc0e086c70b2e08ac0d88ba10742001454b88fd0d36123c1988b9681b7088c11580db0dd10d6e4a989571b062a4429d8a91068a13841ad83b30c6e163a29dc8b50eba394468b86830f0e205227bc8c3115e13da061c55b01850ece4a78d83078a1d7401d864f0ad21bdc0e08d6704be0d6c4de80dd0f0a22ac2378bcf031a2e541d981f51aa90ece1d983ab1bb20bd21adc64f129e1bdc12f81c11b061b1c6f187e309b207d45e740c393b61574061855f12a61bdc2f2864f129e1bdc12f803b1b060ce43ae83cf09c214ec54884c50f7229f45ed800906b61c2c48980d70ace1b4c70b45e592ae179453d8a4c8187156c061894f00760f3c4a98a7b0c9e1bdc526825f0662240418f828f1191030e2ad80c29a770ce44a783cf0bd60214788894f15023882548c4791435030e69d80c308de0cc44a7803b12a6193c37b81c104be2e5419e818d0b32133c56b40c392ae1d7469d855d129e254c69e89530c9e1bdc12f81c10eba12144808a1b17c62dc4472812d0bae2a4417680c29a7b2294751855f12ae138429d8c1e9a77359c4a94a1b87ee286a68bc26f170d1e063c0878b11553456480895312ae2f642ae8a7b0bae29343714d03891e35c244cc26f0da11c6644c87188b1f1d6c2c74a1b82ae286a29dc94f00761bdc3278a7707fe070412f853b04d73804514426384c609aa401c5d710052d4e4f08ced12a6193c718826f1d31205622788148487254c4908242917b157c09b81a68cff255c4f0855d0ab629ec52685e592a6193c4ab88cb1e1619fc5a985e48fdf22f434f44eb89d632ca1f8c7ef07e12f3676483a096a7255c5a98a970b1a06f23bdc77b0f162f32677c5d712022f62535c65b1d29196632c8a6a99db195c31b8e3099c318dc6fc4c9d916a2292648cc411d5e1f0c7264bcd9922327226ec90117990f9e26e83e71ce125867158960996b31bc64c441f883e108c24e458f8aba163a50ecdc51af51b260ac81530d91150631b87b50a82287264ecc7b1bcd326e0ac815702e52c163dc8b049933277451a4c8990920f8c4004773858e0ef43b94c399d0a1ba2574c8cb1871281619883350195278637b8952939725440a98a2d0dd1270e3b488cb114526a640f85d706fd25864978d92924b2e745da48c9810a2812463c8cb1d1d1e9e6e58ca514511d661e083d119611a0e31b88a480cb06c4023806487030b445ce8bc086f70dec4e183808b770e7c22c8d028b4323244928960867705ac5744061929e022403089a90b75023e047833a8b2b31c442b4277961a0e82119c6ff0dee08ca106c0010e5e254464481e3030e175c4a4871712a6272c4908339077a0b1c3ac871103b23a7c3378341197a3b1c0428089129e08342ca8bd910b623dc47d8277030e07640f18e9f12a6175c397895119121d64388894912421c5c19c83bd197a3b1c0448085129e08345ec885b119627fc35c4277987a09dc46386b907ee11e453342778e7e204c3d3420d92aa06fc41d89ff071a232c13b820d1b3235dc3de868313c216824e5c9210cde073433389551b3605ac4e5883b129e27fc4658ce11b3110460f684109913078c0c385d70eb220ec4004c87826a0cce1998d3c98eb20dc37b8cfa98d304547304bab89062eaa493c8c9124d136626c894e82e305c44a84c6582ae119c5234c539a7e22546a04a1b88ce286a626ce41171e259a608c6d51bf528d66c98a35171f2e3c6414bef85820e6211fc161048e08fa06fc94f0492037a5f3c94f07821d8a437c86f17dd2f564aa89951b1a08da029ca270742014c4b7492d839a1bfc6fb450f8a1e24b45b2852a97a7289c72b83a0930b26144a84bbf81ae03842f08d70977b0e6c4b149b9924226e25dacd7b14e2271a5d5c951009e09940d04ba986c62b245a54ba795c22bcc3f948d5905e2044406468791aa1a1c4784391958e21fa072cebd01ca2f8a1c7ca271bfe289c1c7839119f12e5e2708d1692630cc42708dcf12612e0e0c18d611ad52d7e295887e92bf113c4af41a983522542560c1b7035306a42cb8133008a1662538cbb110fd102e205892d16ca370a4e0ca711b891df64e0877c956321444ac89c505a23132086c33102190cae60e832a946b32745c149eb993a2e5a4b3cc9d12cd279e64d8b968bd331942f449dd98ca32224e7cb5f0bd114465e98510938f2f4c5f344d789ae2ea24dbc4d71755002e26b800a88eb11d45d4495988ea2eaa428c4750015) (ReplayFast.packedGroup 6 0x58c072803b079e24dc749808101c235a403341638a1a253c7518cda81f301ec69340cb80260de4326895708ce087c23c850d046205ac024856f142e3a8c66d40498092058a04ec379002614244a9809d09ce1faa04ec01306f220ec4ae85b30c9219744a986f7013a032c4ab8479046205ac1b680f90796341c74180dd0fda148207cc379002605ac10f82310196255c23c89530a1a1d2441d865d0b6619243bb895d06da13e428182290d360de4009816b043e08c4065895708f2254c286865b0e9220ec32e85b30c921ddc4ae836d0dee04dc1ad80f9081a11dc58886070aba30ec5c88b0714da166207cc957026a254c37b801306f2143441d8231045a142455483b301f11a6e09e86c90aba1a6c5c846c98be2255c303843b17fa1b2420c469b94da1a6a364c10b1361181e4808e1f107d11de4ba89b087670e9c2ae8941073103e64a9883b01f10db61b68956813b196c06589571202344c065895300260de428687491076257404e860712ae0a8423c816b162611dc3a081370765027637b895706f2196c1f5809c8d3728541d043b392a61bdc284865b06b60ecc48082291daa247477a859916062c1c139869b0fde1c622d9c01306f214344a7881f0e6e26bc4a940cb86f2004c286850901961f3c3e88ed512320ecc22c85b28caf208c0a845b38b66195a343c7b9186d19ee14783428cbf18e431b8e7c894f00ec0ab8cc918ca129a32bc65b0ea6116419b88b10d0d19261e883c11d7d129e76986688837224c62984a7083515be5808c870279049609288ac86f3004c32489530cb61bdc4c6837908f2195a290c56f12b50de632d86f7131a0de431b85208caf286c751464d8cde163a324c9530cb6255c37b8921131a2f2c3e887cf08b118f63b5876d13d1030e5a980c28c63396444782968a771924326853a8c0f20bc40888048af732fc2bd431b86362f4a2f2cc970e11178e1ef82bd1a2115ee50c8451198d12b665f86bf13c511464f38b8f13d50de631c8df486b311ac20e40bb8cae18dc4e8408f8176023a16ec24d179d085669f8d4111262b3c5f68b35112e2254578838b0ab6364410a8978859f2bac4d342c39552373a117c0450dd1070663d8e2b01b506a616e8aea80cb14d403283a083472d5446188aa80cf17845c88952804b2c445138e0b10c9004e0098d6712a5004e32d801312a6009437b8d0f19da18e474c4013804a07044a9801300cd02761508483009e09940d140138cb615ec48086f71a1e26bc6768639000239f4009850b1365019e01289530cb61bdc7518d0e804b196c033895312422c1404e894f038200940d4867b02a609347858e990c721d9c2288b8708de0f3c256815506b208ba158c3eb1aa2045a0d4c95300ce196c7858e990c721b1a033c2c300cd068e4c289cb026e1e3a033c1c112ae0a844a980250cb60b3c1ef832d0562196c4ab89011a260704167832d15f628b415083df06f2120c4a7804f015a03f40d181a902661b2412c8066859f196c16789528a7f0cd45e242b18dee1b1c31b86391876175c2478a7506f107064a981c11e161de467741c18cb607044a986f71a1e18e431b82b1120239f2290c9011cf90ac60e085210cb6254c37b8d0f1d46381431d883b0eba196c37b8d0f0c7229f4158453990262d52290cd8f03830b0c0e0436d929e09343d68b01022d0b0e4a7895701362cc20e0c9530382254c32d86c70c7218dc32d89571202344c167832d0dee253c012875d10761cc473e85d7145e29f4004880d0db623d44898623056e0db42e78793015a30a4161434995c21482167cea30d8d0b261a28349154104860908df085870f8c4ab80dd0fce37f43d380fb1871097e6388c83133105b671d84a482a30cb41f18bf2804b054432d89e112a6363c12f82c30db21b344ed80251a1e18dc44c89010eba29f40b6821f0c7a0ac473e416d92a6054436c865b13c21b344ed80250586343c0b6855f15c60b3c00089ae8587054432d89e10db21b34123815104be0b241618769059f054432d89e112021b646878637113239f40a88d8f0cb627844a98a7d04be1b6436689db1a1e05b444c88d705632404004865b1a1e1b64366816d1cd6178c38589af1e1e23d440987231226188c34f8d8715e21c1430382b1021a219212fc65b13c23a8c687415182a218c46ba894f0bca196c36b8a09129e021426c41518a7205442f2415580763bb20a8c95312421bdc53d894f0cb6156c31f800502a20964126873082a3232c5828921129e00ec32d825f02aa05640a889c31bca251c67b853e84bf196c167894f00760f14480825f149a0bec6058a27186606340968d6c8a73197c31885388cbf253c32f87e308de00ec4a785e50cb62ecc0c489531bca07d46aa465f8cbe179431c86370bae255c32d8d3b12f51b4e64b80191b59197e4a9825f0c7218dc63b84af0f7e196c480815912ae344c4a78a5f08b2095438a803b063e197c19e846f1cfd197e2ad8395168a32dc4ef45e58cbe3bfc2f245b38cb616ca19bc82f066d197e2f286370c72175c67989528bcb254c32d894f16e21f3c3e8845912ae1b1c04d8b308bc733b42eb4539916e1f8a1b7c15302b2144a12ecbc90d562f1a010c023004235320f9c1f103e6315a128c25104ba315a00cc0190036353212fc0c30382254a06dcd931c7632d2061c55b01b6)) (q (ReplayFast.packedGroup 6 0x32c4aa81530c15031e0658955018e142401288cb162d031e0688331018e133c26240c78196255406680c7015e074c04e40d18196151c4aa81530956125c26f80410cf90336065895502a6182a063c0cb12aa031c01280cd016e295448089530caa248441d85431196189c54587771b160aec59486f90aba21c431e8580819b032c4aa824d12a600940a98239192620ec0e685431196090a063c0250662032c4aa8547049a054c270837909060a8411a80b71202047c3cc80d10a12140427a8225162e22d44368ef5104e06dc4f489fb16060a3c096880505120f441b28081018e03341d08193098e0f6c18c40d18196255401284e106f2120c1508547046a240405b8205116a07e40b1895509c20cc41268153026610cc44781311a1a10d406880cd1d120d9426584a1008210720b1c0cb12aa09344a98655004a248419881530e8a0fe40b1800309323bd20b1c5990446032c4aa8953004a2484102833102a616645818b0707060f6c14484a1098e264420c816284472c0c583859b0dfe09cc111411f826a294408f843289331bfc31f44198dfe2302144c59917ee0a241d0423586f20a8424180cb12aa1384012833102a61d1454287430dfe099c4a982350a1213d448086a510ea21dc4f88587160e20ec545841915a908d6065895506f2093411c81d3046910660998433086a1074583827286f3009441d854312a6240445a8a831242195452a8b29057621e443b8378804b1d7401242c1883a0d82012c0cb0a8e25541608153049a255c01283ff07fa1e64542849909ea1404198815508d610740428360845711bc351402581962554160895709c20cc42a3824d02a60f3c480849b02aa302c23786a3090a08946d3878f104e106447288e7045604dc00e8b2900490b064ab80cb12aa054c35884b707fe0ff45d6423592aa054c04e829b058202bc11a46b192ae0e5c06581cb12a91a8e198895502a609340aa846b0076093c542874304ce10ac20e828f15ae37c233ec331049a054c127815505de11ac215459d9076361a111ca4f12a618fc1d1892b0796088c33e42bb92a624842c382bb0d4619441cf45699ac6351c42689f318a2205c690858f1a661ac2243c83719f5081624382048a8f15a44a9859d1242195430488b71d623a643b386350a8e22b43b28b388dfb1bf441e89268ecb21ac594456992a61d942b4875d120a032c4aa8609116e1e3428489bb120d1e3606589550eca1ee46d3878d15e91d963c68957019625543b283ff07fa1e642578af4836f06dc7658598840b099c102476586621e9c04287648f4f255c3c68396847b02ac11e478f92ae2aa421781350f311e3606581cb12a91e1e5a183d88edb353c426476b8eba05ca3b2c49b167d1d6637a86fd12c91536453854c8e93224c629841b12ca1bd46b84729908615740d5472592aa05940e989908e2b2d0c6d2470593ce1c14228470f9c823134382c7a118b11be63c68e0912d91bce4c785268d37205c34d431b8742011c18d46db8906233236cc38d0fd1196e505865a8c93148432446d7958e111a368cc17190108a656382288bfb284c2fe469b95461a6a364c4dd0a29158669085608d7731ec4ea8e3b139d1a6e5058c6b0cb71484326cd630c9312346a385b28c5f205c63586079416358c2fec5211a8e14542d9c84d09b9149e66a85268b1f1aec50845758d7634e22b7cc07142115866038d388a9f331c4fe452990a22712005c00b138914866bc89a289ff35e44d644dd9af2269225ac0890d95043645b810c88ef15442a7409d8b8a0272030c90311fe2d8a02fc05f00c11196273886e881b003c6e94407801a3802082c0170209021e0348071010d0fe632a84dc87cf13fc1f3435b86b6254a1d9cbab12a10de60c28b8286db078c2fe40bb81762552195cc1112a904be0e7812e86270cac189425788ca095a0aec1cf02b90aee330857485370aec14d42c1801a0b021a4c96103810cae287884a8463078c0c286f2845b2b34638870f069108a61958b80843f1bdc2144163834e165c09b86ff13e1032e4a980130c9e137203ac6f91081019e1de88448027004c03380750196058c37b895282c71b5c32d86d11db6292a065c3790196093403a801300ce0fdc32d816b0b7e292c19a84671992055207cc3cf1a4d039601781308197254c033801300ea196c4a78a4b0f9e26ba061c4071a7d01d64a980c300ea255a061c95312ae163c0338013096a127c1bc816b018609344a98ac308ce0552061c953129e1b64480895717b21f443e78ce8813b0a6c5f740678cb6019c52986f712a501d636b8e0d0c5e14a2033c06700260de40b5807512ae11e4480865b1a26254c04e86d9002601d44ab847908ce0de456f8ea31c1902764a7824d079e3af401d809b07f2035c5d08725026a065c72287d680eb019c009846310760de40b584671196196c3ae89530b1e13c437b892101862b6407a85810f1a1ca40c7807500ce004c23189530b1e08344d74075929e093470184a102a9019e4a98d6712a6004c1bc850900ce139c3f5406792a6004c2338379043e19344ab8479046208a40b580cb00ce0274009837912a619344ab8b0f08ce087c1fc850d046208b40b58133026a039475e803b079e06640b78a0510760e642b08a6900ea03e2072c95300260de4286894f1d46336a033c13d1076) (ReplayFast.packedGroup 6 0x195452487cf066a240468987eb0eba032c4aa815306060c1c57b806f070e28b415f81f90db61ba449b826704c211b41ac404192a6010401289210fd502fe2b78b20808300944a98ccd004a254c32a8a49066a06d402083cf027602fc18b84a6817f04ec63383cf004a02fc0db8cdf12a60fe435f87eb123a19545248335197e34743ae8caf036a2d445b38d2f18f6032c4aa824d158e2f7c6a78a7d16ca12244ac82d117d61aec35e89e3102e3aec772818f01562b846e18dc51c3607046378aa3027a320c6358acf1ac60c8c5098c970a42047a0c7c085079e00ec4808655166203842a2883b0c2e17842dc8813104216c45c8869f14e61a0209dc3cf004a02fc01d81b712a61954524833507f2255c4808d131a3a1d7465781b516a22d9c697804118f62ec40658955049a054c5638bdf0f4222d411189d5090a256435e8b6505a22fac0c78dc51c3607040f08d4f1d7a2f8c5878467145a04b434b828f04e6325417e8a2700f604ec09a81991825078666f86bf197e278c40b8aa318d6358c5098b65027a34fc6a08b25087a2abc290848d09ba21346a48d331a4231446618cb3044e1adc11641b7804a254c32a8a49036a010414480cb12aa02dc0da824d02a606dc5f181e10d0906de012895307f2032c0da865514921d7445a895512ae24046898485045e1ff41e080b70fd6247448983350082054c53e80851d762cc445c8af11722157c2ae8af90bae0ebc0db8ead1d9a16640fb8144851300ec3fe83c10196255405b8335049a054c75d8b31010a2c3407085450bc22e442af855d15f2175c1d781b705163ab41b88914846b06c40aa422f82a6099441386568447103c287411f891a32cc26e8cc3023d06d6012895305761d7401289570082254c32a80cb12aa09340a98901149218241218e67066a1f443e7828f114e30541118453088624343cc8bad156633c40f0802f036a246a111c02512a6010432a875d048618244808e67051e29244ab8335182a032c4aa822301661e6455a857e844700944a986550eba090c30489011cce0a3c45b8a4910ca02144ab848501a20f3c19a80cb12aa09340a982231d6a0d7c448859903ee111461241b5833606520aac265045d01060128953008224843f54041804a254c666802512a6195450786bf14920cd465f89011a3a32bc02084571a9e34bc4ab876918f6032c4aa824d158e2f7c01d80bf079e05541d8804082ab337c1218b5116ca12245b3895905a22fac35d86bd13c6205c0aa8c671aba06d469f8d41159e2c9421e83231b262a8c6358d631426148424684dd109a35246998d2118a2330c6598c97190631bc70d8dc51b86021457080ab00fe1e720dacc7b01962f7c01289530caa1da4020845704862d445b38a0f091225641688beb12aa255c4808a49066a05546338d5d195e02fc35d86bd079e34746a78d2f027a364c75d8c8f1a9a0b641394155879e00ec126815305ce0b6c170828907ea05540c4827306ae04b451389fb17f238d20c7c40f0a5504f665f86bf02790336207884e808334bc3b4802512a619540658955049a054c5638bdf163a2b8460e81b519be063c65f85bf195e010435f845516ca111c4ac8ab105a22fac35d86bd1202090c4f1853f16a2370c6e28e1b03822a8c63585311a3a021401d8d1f046a0a246334041804a254c0658b1d036a063c35f8caf197e337c5708c1d1a5e255c32a8955049a054c5638bdf017e347c0668b51081625641688beb0d761af44f18d1d1202205c29f8d1305e200ec4ab876912aa09340a982e705c222d45ca818904e612140968937008221945fc878f15650bc6633823508ce33240aa4235983a2d44205895905a22fac35f8caf197e31ec6a78b651b86371470d81c118de3aec5518c8318d6358c50985fd0a422b3c246832309ba325c11a884c819b00940658b1d036a347c01d89530ed21ddc0c7883b12ae19544aa824d02a6059c3048901116e29243f5824305da399c432853f1a2612143e78467058a034413988a7019a1dbc65840cd85e21c7c3ed87210c3a13443c9855d1cfa2aac1d7836d026e1a3445e87990b3a03320dac0cb03690aee3dc8c7885130b9c170833d172a349c139c08107160d920fcc1f904850916715870e84873a0431a89011d0218b473e42359b6a3522115c8a70fc5088e04281e506b907e63308906831f248c0c741d38c5a39a20dbc9551ce62ad41cc86ff04ca340c03941b592aa02dc5698af4833b099478c4197848a17e20c7c7c51a55059e14786091202399a0b1c7c513e904f64f1869a827314bc28e8606823f21346288ac51a9103464ab8133087e17c2063c4dd091900963ae80c7004a20ec13640cd82723b8a063c0cb11a5010601d824d02a60fd45ca8937033a065c09e40258eba009419880cb12aa151c1268153049e00ec480804112aa0cc412681530a12126c0aa846f1a35010606384b7093e2644020815504ce11ac20e842b15ae0342063c0cb0a8e25544a980c7004a24041e781530e8a0334057811f03023af423183af002e1c940ce81b51d321bfc5338629107615742c08167031d047e06589550a8e00942678331049a054c0aa846f1a3503461478120819b0cc44aa824d02a62244250822b02a9031e01280cb12aa031c28488b512f9031e01280c70196255406680af016622d43ba897c819b))))) (q (q (q (ReplayFast.packedGroup 6 0x2404478895502a632fc68e8131116a24044a785510dca1824758876f06ee20a2098cb510a2a1464638825f1c5611442bd8e410a9e147445a8901129e22e440f853d195e2a3465984931ac604ec290848d09ba21346a38d3f1a822b3c20d8b3517f2225c1e681310ee2096423b4535929e0ef440f853d019a0de429a88b5129e1544372860902d23ae475888a70b16104a29ac951058e25544ab84671d9e143413b8eef03ca047a13bc95112aa119c6608c6504ed0a7614e865512a50a764ab89550a6a292419a8957053a0afc4a7865d08ce2c541fd89b30d6d14d63a5895112022c5c0a98d130f121e2c524833512a2120c150894f09421adc15e8b19190a0f7c743848f070e172c72f86ff104d14be495843a89db25445b284ec8a3f31ac2988d1d045914564a88ac716ca2d445ef892889ff32fc35f8aa289fb34fc6a08acf1b5a225c2ce86ff1de90e465b2839112a113be563892489db2b1c5af44d1997e147a10ac98f0429133663585311a3a010210ac527008105b669f8d41159e085444b88471b0d0106690857502da04ec3a385211a5e0102193c4d309dd083e0108019064e083c2698cd103fe04ac66544cb92aa143408f441f892619321d9c951009e09941f58153076608d420f8bf2852b240414a41318262253a232c64f0d42184c34e41318afa04c217fccb308ca31ac65f86bf05fd08d60a98234892732fc35f8492898f1d2c5c544bf88b2336a253c74b1a3512864a8804f04ca272c60244998c721d5c4524497932e313a232c6bf1971115637b8c351a523682223c957119638ba21ec6ab0d5d10ee4ab888d197510d641b8a88886734fc6a08c5311262b3c44b87590999103e300840e8857221c44487590e4d0e4615c8390848309044aa442792aa316c572420f8032083c193441983da07744ca440f8c5a1a9a205c54b0e961a0c4d4440590ce254a1fcc74b103e20ec0e9880c87eb0c6437f8d7c87e7176c6f543e98dee35f21edcb9b1c910de63e88c7e86db2a542e3435b8dee25aa1acc24702a6064a18dc31b12a90d5e4aa89ed144a199c37b8a2b18650d360a982bd009a0314571434192aa248473d8ea1066d0cf66a58b47173a2ed46a58b770a75074e45d81d30fc10cde33386c6863b18e46704309973a0c2218dc2470f290c6666c8954861f0cc433443099af60a2217fccc30ad10bc61a0839885cf207c39b87530e762caa16ec4750a510b6e03883a085b332cc0644139997e32cc2bd813885a3319c42b42bb973a24e401080191a9a084462284e285732b2c5d3894e81b731ec5f58d5d01b6364c6a5825d06450a265388510850b05544c7425184be32ca09cccc3027108b669085750276148428a8b3709b9089e31088ee836f348c0db40bf9a8e02fa111cd290c4606920fcc4bf1d5625e20f9c32d0a1a1dca0f0cb6b073106de6978a131a66352427f848d10f613720dac6b718cd0666386872f10b622120c7c25f192e357c0f982510fc905b62c7864882ab31ec0b684e2827715bc50987471a5d04c62ec834c823f255412384fc81ef1f1462040eb942613b2064cc6f197e12b42bd86bf13fe330c40b8c6b0191009665786bb004903363e7897a8197255c6978a5d0cb503266b18c510101027645b8e748103351c6908d33017d011e1cc8333019100960e086bd027900760128953003a240414a401d804a254c666801c808334cc2468d490b6500764ab8041004a254c32a80cb12aa1d7448083f914921fac68983350542047c0408957023e0104012895307f20a843f5891d0caa29243e787d1066a24046898d1d0eba32bc2418d2f1762032c4aa8153158e2f7c45a8b65003a31141c58e8700de0efc6028b0719be033435b884907b60fa41848ae1088e2b3448d895915621fcc1688dc517d6386c2f486bd008e15ac6a78b2b0f022d441168c99027a34fc6a08409087603dc0d38cf90dfe0fcc0db404792ae0a8424180cb12aa109c09a809c803b00944a9865514921f443ae87cf116a2d944ab811f00820fe415083351202344c68e8caf090634bc065895502a62b1c5ef813b01d6000c00e81b1006a011c0aa8ef5155e069c18d8ae10dfe098409b8c1d06b6111c38c8bed12b22ac43a082d117d604c415080b707820f7c6428e55061a0e2418e89168263337c35b8acd0fe6371470d85e90d7a04c44538609137e2aaa098caaf12a62ec4563802501962f7c4aa8b51126e08b42218c99036903ae020802512a60fe43f589570caa24046898a49066a1d7445a813b023e0a844898483019625542cc83a115f62bdc60289b510920c2417f848f123603ac0c78e7d0262157419b8aed015e30ec2b58a6f0eb104c601287eb12261954480875d019639f42ae833715da30ec37f87591566114c53e40eb8fa224044ab84270e820a1409a843d02860e644fd807b0c0632541e8873c81030f3c075808107163a1c4ba83bf180a3ab45208bef0c2e0ebc2d6819881d70f3c01d830f1202255c24180cb12aa09340a980eb0a6a0e8417b82f908de0a3c0b38e7e81d7255c0658955049a054c00d8133129a1194075813105ba3ac20dbc41b0b9906d66a7813c833320ec6518e7c831f24046988603051e27ec68482b88277255c1508483019625540a981331a0e1b6c1d98827129a157c18486ff080a123c61d411f808200944a983f90542) (q (ReplayFast.packedGroup 6 0x3364a880f312ae03343ae88b71d0222ac316878b12a639a44f7894f03ba2a82079c953199a2f7c565884f12a22d9436b895900be2e745e08beb174a2b8415c894f15e613bc0988ac712aa2ec41c8895316a238f463889dd0276070c2bd877d0bd2313465f84510a9e337c6358531135634bc4ab87090a3e34dc6a78b0f08ce2ad45b580f3036e075c2688bc702a904ee565895117be017c4278b650dae2e745d28ae10572253c57984ef02622b1c4aa8bb10722254c5a88e3d18e225645e08beb0efa17a44ee8c4d197e059c63d825f08a2153c68e857b0a3a054c6978ccd107632bc1f986bf1966330c249813b1a9e0a741168b350a4e2ddc142416792aa255c4a98ccd02cd077641d8a7d119e0e92066c3bd161a178c4aa83df019a0af424182a102d62c3c28b8cd71d9e090456d845f16f635fc20e8ddf1cbe136c302413196ca0ae45ef8acb109e254436b895900be2e745e08beb0efa2e944a98bb117760cf42f481310d7a333465741db98f609120e1c94f13321adc168413b9a5e358c02f83bd161a0cb435f8caf12aa2b4c5d889530392071c4d5894f15e62b845ce8bdf16ca254465f89571596145c5878ab515b62f543c38aeb04c2099c6d68db7017e34cc6908527131e05540e18bbd037504c668e8953026225444aa81db12ae2554569815312a607240e389ab08ce1f5c7678c7d046e101c0198aeb033606540ef812b03ba333409d41db916e25440a98953038e07344a7832d02d21d7441d87e314fa27bc31686450c86233c73e89031a522e442b1855f05162ad456d8406826333344a78cdf00be2d9415c89511596213c36b8b9d174a2f7c5d88bbb067a0e444a9895917822fac65f8d2f195e1afc4f1881703b632fc35f89e3195e253c66f895100be25540a98b6505722b2c42786d7173a2e945ef8bb117760cf44a9895917822fac6978957090603cc6a782e718ce31bc65a8131027a07c427e41db98f6070435b883b0eba0fcc27f8c670c2e31ac63788131042358c641818f0e12348469980bf035f2cd42c3843281e7071c0e485c512a2253c0a989ab08ce1f5c587875518fa28dc019804d044203cc3748c031076272c10281af08122e2417b8209064e0c420b3c3bd161a2b4c4a88153038e0a8424189b30bc60f7c52282210716209c72f413b865a269a098ccaf129e277451a84ff0c5e2cd441d83f2819b099c272847e80bf017c32a895280bf16fc066813b02ce04c44a8816712aa017c4ab85c108f208d44808d130a7e09a45808bf307ba076a098cd4f1596213c4a88b650dae25642948bdf0262319c33c8ac716a214ac6e281b917d6337c0f08d1d0049079675d866883c32f7c70d40258d7e32fc65789cf0d7a278c63d8d2f12ae31bc65a8025190613fc69f8d41159e133421f83230bc9076e0a982470cd2134c26a81f71e09059e02f895502ce255c3ae824312a205ac480853f1a26099411a882b0b820f345f983d11d5504ee4a8895500be255c09d895500be07cc3ae8242827708d44808d131d760542066c95500be255c4808d130a7e128202fc5bf0262319c5ef8acb109e25445b286d712b22b8415c894f15e627040dc8beb195e03345a88ac70a3232d402f8cdf0a5219e44e786bd1a5e255c68e8901149223c4689853f03b6337c0988c6717be2b2c427895116ca1b5c4ac8ae10572253c57989c103722fac6578b51158e14642948679139e1af4637895503c204c470382bf12ae0a84233895112aa347c6ea813a83c331ec68f8c831076119c63789dd02a6253c6578d2f12ae319475d8ee5048e19a42cc81f71d6a254c0c583f305d236b464b82d883b7353c09e8d3f1a822b3c44b89530f7a1674658883b123a2e442e4881310421d2209dc467161e3aec12386690b320e840f281f7077e28f40f040cd8262253c48088b71492182406682cd185a23c475887d10e3e1c8429988a702d220ec55582ad0c321ef4347405f92a225540a983cb0262319c5ef8acb109e25445b286d712b22b8415c894f15e627040dc8beb195e2d445638519196a13fc35f8cbf0a5219e44e786bd13c614546378857133232cc249853119860cb469789571a3a24046b18d130276104c0988c6717be2b2c427895116ca1b5c4ac8ae10572253c57989c103722fac6578b51158e146465a84ff0a2a31bc42b89991966124c6978d1d1ac6292435f8cbf0a5219e44e786bd13c614c4661832d077a25544ab82c70a1a119c5bc8ecf1caa0edc5d783d918f61fec1f0805f077a0e2c13b405f80be0bcc233851512720ba40ed84ca85e7263c2938d211a6602fc28b8a5c80bf119c1798365007e00cc02f8c7c8827353c02085210a4e12344c784dd109a351c69f8d41159e10fc5fc8323127231ec1508483057a0f7c7438e5e879704c40b3894f0dca0ef44808a49079a0b3420d83bd129e0b1c2338553092a16641e587fb0825106e52487ff04850f965608950879b240429f8cbc826304c432a895286ef177c1bb429d8d7e32fc4f1894f0a2a31c412f857b0a3a282c6c78521195e32cc20f4131929e1adc14e87a117be2b2c427895116ca1b5c4ac8529158e255c4aa89011a2622d43a58485045e0ae46e281b917d6128c35d8c7b0a6a34bc6a78a6f162e233c098437790660f92098cbdf1596213c4a88b650dae256415c8dc503722fac4a78af315c2) (ReplayFast.packedGroup 6 0x213c5b286d7173a2e9457082b9004a2f7427789590efa2f045f585e90d7a00a45638b51041631c464c86bf197e278c27f851d014a266442b8c67103e0dfc1bc83370f9e1162020ccdf038631ac3848d63008234846a78d3318ca02fc69f8d41087e00b44a94029929e001c3a68952804b1afc657894f000e2bcc5b282b915c22b2c42789510dae25640098b9d17822e942948cbf1a5e00945a887f9158e054c18485250bd21af44f180291a9e03bc4a986bf197e32bc5708951000e004c4a78af3159600943fc884f16ca1b5c4ac8b9d178214a45d282b9158e0c2429285e90d7a278c4ab808b038213fc28e8c7b077a2c340148d4f02a62d44052825f01c600647648c970fc6320c31b863918de23ac63340ef99be03ec6338c6f196a13fc09e84cd1a7e35043848bf903863a8c07780e281f73bc445a8753103e126431b880281e73a8c01680ef9d921f8a071c21117621ce2052c3e90dee0cb46578d2f12ae32cc2498d63142614842468f0f09ba05b4613404382a605140d881291b920e6402184068053254475d895718ca254c014802c80bf0fec052402d929e3c3c3338c4319621d7475183351026300462488530daa24cc092402988ce319423c8ebb04ae0b1c28683bd065a2b7c0cf8ecf076e0f641d0866907c20e6c67c8a3b1b7600cc0ef807718f90096003894f0e9a254a003cd1d000e33344a9400792a2017c003802d12aa3aec4ab82350b32032c66f80291a9e2b2c4278b650dae2e745d28bdf158e2d442958bb502a625645e08beb0efa253c35b8d1f18ce310c75a8025066a0a3424182b0819b25440a9819d18b628da065c955048e054c1328ca5132a0ef45228ab48053255c4a889551016054c23c8b0f0eba00a42298049014b04d40e38e228093316c0248398805325544a8826512ae109c57283fb026a071c51e8b4f01c617c45bd8029047603bc2cc81e703da07bc05281f907420f440a1835c805b255c003802d12aa202c4a980c9929e254413288b70eba05a46218b0b0eee12143e785d7114e241c31083af0d862c3c09b8b27073100b64a8800712a606fc45b87e30c6618b431a811f12aa25440038265018208dc28284fb07c6255c1de832d101635443ae8b0d090a0f944bc8a4501f6254424e81a1026a0e845a1802c800f254c6668bdf1596213c4a88b650dae256402f8b9d17822fac5d28ae10572253c57984ef000e2b1c5a886cf18e227743be85e9189a347465f8d2f195e1afc64c89e309fe14740648bdf1596213c4a88b650dae256402f8b9d17822fac5d28ae10572253c57984ef000e2b1c5a886cf18e227743be85e9189a32fc35f89e31a3a32bc64c84ff0a3a255475d80cd1a5e255c28683bd1a9e2ec4586808b18f60a7412f8d3f1a822b3c65988970646330c2498e33094a0852064ccdf03861c2463584cd1a6e34840db8d4f1a66134463280bf0e0e2d1c5d881b509c5022e1de8b0d048e3aec1508483057a0f7c1a68e5f0716020c6468a45011601b41cc8ab51531001e68e895317be2b2c427895116ca1b5c4ac805f173a2f045f5877d174a0ae44a784ef0bd22554697895701e631ec0ed8e2b019203344aa894f0a1a22dc0b487e30c5a047c4aa80cd17be2b2c427895116ca1b5c4ac805f173a2f045f58ba50572253c277877d0bd203cc0ed8c7b197e32bc35f834913c613fc28e832d0a1a22dc3f1862d1a9e141427d8957075220ec1fc875d1cd2319c4f78a7d101a2a8463788cf1026208447b81dd1a521d644b2877b1ae2001c659848f092625e41c280ca8193337c35b883b18ce0fcc5348c6f004a32bc6418d4f1962204c41080c8823f1efc63c40f3929e047c4aa80cd0a1a253c45b875d0f021f8c4f781dd0c5a39a455040cd9a3a033466f8bdf1596213c4a88b650dae256402f8b9d17822fac5d28ae10572253c57984ef02622d44563820b18e227740e1857b18d634bc6b1877d0bd2313465f84510a9e14c40798955048e254c0a9823b0dfe33343848d211a6602fc69f8d41159e225c2ce413192a634740988ccd019a337c5ef8acb109e25445b286d712b2017c5ce8bc117d62e9415c894f09de1df42f481db0d6e319c2568c7b18de320c41d83f312aa34bc65781c109fe04e4657894f0d6e319c6378c8310760fcc565884f12a22d9436b895917822fac7158cdf1a5e255c6a78cb1102620840644139997e147c31786d30e1103265d88391031e32cc0d780c88263253c066811f988632c40b4883b0eba1f3c3e88813104202743c588cf118a2e442ee8222819b3474565895117be017c4278b650dae2e745d282b9129e13bc066851518e225645e08beb0efa17a44ee8c4d12aa054c079824704761bfc4ab811f1a9e254c65f8d2f02622544066895701e6254c4aa8153048e08ec38082410542120c66683df057a099c75d83bd065a2c3472f8eef07360e2c26a8a45062237240cd830c826331ec6be825f08a2153c666894f195e1afc41d813907e62cd2066c0cd199a254a066c94f17be2b2c427895116ca1b5c4ac805f173a2f045f5877d174a0ae427785e9197e34bc65786bf0d7a278c0668c7b107638ac098895712a203cc08f41319a9e22dc3ae8e8111560fe453e862d119e254c6338e6907e631bc550880d11ee23ec694881317221d643bd8d7d166a347409c411f858e255408f84671d9d))) (q (q (ReplayFast.packedGroup 6 0x3a8c0ad404d809a001c4ab8a9112a101360038957009a142c004833f01a60ffc4d940d3800e013428589d312ad0136003808f129e2554004807d12a20af44ab80d307be12bc0268d10802f005c1cc40d3868a034a031c6f71105013624183df057a0a8419884e1067e2bec7438063070e28a45b08e5f009a05120eec95116ca07720c2c9550f6a1ebc0c281e30c6e28820eecac7041505266338d5681a7255c24183df0542138448780d309060af457d8e87029101de1a381c900ed056e19b8954802f005c0ad840c83b7213c36b895083af35243b641c39a8e1db20ddcd21133d06e663889dc836f353c29041b58d7a153a0d7ce4113c506864b389e2833f3b844a7419d845e25420c7c3ff04d505b662385ba807f142401f41678a5e255a0acc92b08c9051636d8950827b087c4aa40c9801e101a022c48107cd00264a8800901920112075c55b1669032609e894f0ae2248c32a8d430f963a5a022c94f001225440228d8f000e310c47187cf0662262468f8bc3009201d60a984cf1dca3b045128ebb0cd2289c0a28039024207d4746404580122544003894f1786142c009895703960e5c1fe83ff15b6091c11c400992a2002409e894f01ee023c003866712121bdc4c98075008a0dbc2ae8a250672133c03e81cb1d76021c3ae85c314fa2e7c22a8005179a1a0a004cb9d1596213c0478ae1129e2bcc020895916ca1fcc4e081b912a2353c63d80071a5e03ac0048bdf01162fac0928e2b03b60324004800712aa072c075895112ae0e5c1fe83ff15b6091c11c40c999be1adc68f8d8f10761d7463383f3188632bc5ad833118de1f3c2678ee5190601247608d1d03762d442c283f5031e2cd4064413d81ee001c4aa81cb0a16255c1cb83fd07fe2b6c123823880fb264c2ae80750dee199c2c9884306b61cc431b85a308aa2a1c1ca8a7c8013254400386670dee0dbc09e895712a2001c48486670dee0dbc19880eb0786133c4c3800903963aec1cb83fd043a2d74130826700fa363c4a7407d961a19a4523804308d601f41604009929e1bdc333835b0e620cac31b86390dc220ec3ae85d7101a002453e881312ca188c3cb413d9d46360c65886c7021a1f8a075ccbf173a2b2c427808f15c2253c579804112b22d943f989c1037225446a78c7b000e34bc24d84b101d6001c259849b12a2199c48486f706de2894101813d000e255c4a889090966199c37b836f0936289410185eb0a162cbc39886390c6e023c4a78007130e12cc25784b10936255c6c7883b0eba0ec41da85d701de20345ba8aeb1cc6189209ecd8301e503ae4aa8bdf0a16022c5f5812519be1adc68f81db1b1e20ec3ae8c67188632bc7728ec116b612b46378cb50f9e06ec0248c8309fe2d4475d8c6b1bd2082c6a68d1d0a62063c49c8d630e12134407541358a4a1aea092cbeb0efa1aea08fc50b04d904164aa86f7107632ac3dd87b708b2377429181850aba169c71240b9846a2542047c0b9000e255c4a8810512aa255c00380b906622544047813c820b072c1cb83fd07fe25da047c5eb194a04141fe84b7011d041627084cf020a1312064c70505fd02e64a980070cde255c09283b1017204d440580c88173255c0038125076203dc5e889510962126c0ac89550172047a092c0070cde1d7409281351d0218d431685d710763172092c0070cde1d744a989510962126c4ab894f0bd6049407b88350f8a0ef42858ca512aa011403a866717e204c44068c3d114a23dc29c412592ae254400385eb096612bc5ba808f024a05664ab800717a225443ae84b10936253c607811f027b254c751835a811f3294047839882772084459893c827318e42a0413592122552098c6390c6e04c41cf87d900020a3c1784131875a16443e38665073212d4766412592aa316c18d411f846a0792082c1051b9d03f631087b08173253c40c8951000e25543ae81cb12ae138418d85eb1d7602f405c8c5b1d560cc45148aa9053e08d45b9403f87ee00fa022c7b911fe2fc2003c045000e3adc4a940fb91ee244447940ef961a19a2052c84307e5022e5ce89511596213c5b286d7174a0ae42774045808a001c3d98c7912a501160228953000e248c3e288e9195a20dc4004049916e08aa022c95312a22554003824702a6164c491884312aa1f144748045039a1ca44ca404592461f140d289c912061cb465086d911b101061148950807f0afc6a2402d836a32d2003c007199a254a014c05f0091009663283a0800f001c4ab802512a61bdc3338029007e255c0038025005225444a9802d000e00944058957005203244a9402d9d7608d4016403f9d46144a014c95112a61bdc33383e3077a0cb46a88b0d005227b42898159144e0d5c09583a1008a291c374846d08d603f4131402992a207cc4848ebb046a0e82012c025199a254a012cd1d0d7e32bc4a78af316ca0ae45708acb109e254436b8959000e004c5ce8bc1174a32fc6978957004a2f743be8beb09de17a435e89e300522d44563820b18e2326427f851d008234740458951000e3474012802912ae254c233815718ca0ef4586832d129e199c37b835b144a227444f88a10f4616641d08669197a0ee44818cfd10a60a3c2aa8c85123a244c6a982af06420f6c0c487bd15de0e8c3d58375007e276c2b6408b9a9e254c4a88007002632bc565894f15e6) (ReplayFast.packedGroup 6 0x32fc5ce8acb109e11d45ef8b510a1e2f0409283d718f62b1c5f58953011e25540a9800712fa3b242cc80cb04ca047c18c408f92422d94295807d03822b4427f8c6b0a62038c565884f00ea2e7423a8b510a1e2f045ef8beb195e2b1c5b2852b00fa070427f86bf197e04941eb8cdf18d614c463d8007098e319c568808f18a2330c6de8d4d1aa20cd462140e39a5a10ec0e183231b7d02960168953199a25544a882650c76054c08f831880fb287403e4091800e253c3ae877915d2257a037c94f12a61ed4003875b0272232c49588a911461d841ca806f02d901f653889c680ef255437886d50d9901be30a88588083001c4a9802d0182091c02087cb0f9a0cd449088cb098e01bc3338e43063a0dcc0b9898080df054c1328ca5048e03041de8795039a2ad417d828b1d9a32f4048891508322fec6dd40419682327c3ca402d92a600b42c980071256253c02081f512aa091c37e88371cf21f140e68cad11e603ec40681a319890106105802d12a203f40378331099e001c1de86c10082383a037c171014a2552020c0ef171a3b22016c00712e200b200cc8cb18f6097455f80190b060522016ccbf00fa34b4565884f00ea2e7423a8ae1129e2bcc0208bc112a6001c16e8b51062604146668caf06821afc069895116ca1fe46f48ac702a6144468e85250bd20f5c00b8cdf005a205c27f8c6b011e3144661894f15e62b840038075173a2b2c263897d130e319c2378ec91baa038c0f0401789060a8400383bd065a0d3458683df1cbe01bc041838b00ee105c2118ead002d034e03a8953199a1afc0038341195e253c5658af315c22e745a88313089232fc427847500822f0416e89511076131c4be8987158e054c1f98b650ff2319c76482891a3a07044e689cf1b6e06d427f851d01a601d435f8caf197e254c5ce800715960cb458680ef01c61acc0638bdf1762330c249815503ed034e66f80f318d62f7c04781dd01a507de379808e8033008400c8210823f1d7441d8951000e047c658810d12f90416082894f000e254477e875d1b1e32c44be895519360432082c34512a6001c4a7895111961d744558ded171a3b240fb8105099e0ef407740db92a6164c00385770e66210c07b861f065a236c1de838d197a32841cf82270c4212d42f6407d81b6254c003807d03ea081403e895301b6164c003894f12aa091c37e88371cf21f140e68cad154203ec0d1880c840b368c73c41f592a6164c003894f0dee1bec5d18e430cce20c43e687cb11ee0c7449f8ce8834725444098153132a1bfc2e885dd034634a20d7c7b3084a2a9a0b9c85d0d4d01f606d807d02e2036c03e80a512a905c600388cb192102964a78ab9000e32c44be876b03ea254203ec0db077a05c44a7895312a20ce42678007014a1bdc333899300fa111c515855f00a217ac064875d026205ca052c94f12a6254400388cb1256255428580a5035d05c6599894e81fb254c00385770eb603f206dc00701b622dc4be40db81b624bc10e8caf16a21afc1028cbf1596213c03a8b9d08ea2b844a78af300822f0416e800702e20814196821f01b608746578acb129e2bcc5708075173a2d4418984490d7e32fc427847500822f044a982dd000e131c63389cd1a3a25445638289139e32d41eb84ff0a3a051424981e1042a1acc28a417199be3bf435b8bdf18ce1fe45f584a303ba273c0b840db843a32bc565894f15e62b8403a8b9d16a20c4c22486bf040a32fc427847500822f04003874705ba25445638289026a0f5c06d8205043e087468e8075000e131c633832d077a32bc65f86bf1596213c5ce82dd08ea2b844a78af300822f045a88313089225445638289026a0f5c63d895303822b4427f851d028a124c0638dbd0a2a006435980ee81b73bf435b8bdf18ce1fe40ee80db018e13fc68e84930a3a04ea10fc94f15962bcc57080750ff108761028ccd12a5082e19884cf0412001c4c3897d098e082a10ac75d000e131c68d8987041711bc7728d650cd108264a78d8e840b001c10288b712f906be4aa8153035d08164a88953000e253c4be876b066211bc5c68a4703ee0414101c4cf130e07e6772866883ef001c3b58b8d129e363c0f6c75d0662001c4be8951021a133c4c380ef0c2d06be1fa81ed1aed068665f86bf034224bc0d741f5971a04320f8c6ff04ca13ca0acc94f185e001c7858c811cda056425f87bd0f861c4203ac00700ea29ac03a801312a1079e55181e6834331ec0d081af1c762b4203ac00712a60a54003895312a225540a980750eba22fc30b810d1a3501d64a8800712a625c445f8955077a0cc4480807483df176c2ab8b9083db194c4e941e7902e31ac09d41e5877a0f4413c408f9a3a1d1c2b78561011d070e69b8a13036e123426e8747038507862ca84ea80cb34743a3806482e31d1c0dc8d93036a2a8c6358531141606dc24684dd038634dc6288cc31b7a165463388b5094d051668e87470277358c2b7808e81a736cc063cc7b04a1023e0db81c3018d01962b78561036e070c3644007800e254a026c90b027500265be83a0800f25444ab8007001219bc23c8b0f07ee24c400682cb14cd00e60b8816b02b500264a880d3129e023c0268c430f9e1f4402481531b1e20ec68f8cb10012001c19884cf1dca3b040868ebb07421e0401c8b910bc20192069c04d12aa)) (q (ReplayFast.packedGroup 6 0x254475d802318ca16641238467129e254c002883b07e60154666800712420afc231875d130e29140058ebb000e24840118005057e005c586808e80171adc6588c431d4a208440983351d6a023c1d0842b0cd20a3c150805f082e0efc4818d35063d0016003805512a6253c00c8ba30fa21f3c078805512a6006433380071242022c05e885317ea253c01181f319be1afc6578bb115962d940ed895100262e745498d1d005a0e04005816b197e2d446328ebb08ce2b1c014852b09da19a460089a7051234b421d80050042022409a83d7102e01d434a8bc70f7a07a44eb40198032022c4a88023037e254c00388cb0eba103c45b88ad0c6a175c41d88008033022c4a88023037e337c68e80a5195e32fc5658b650016076c016838117be2fac09a86bf07ae205c4a9800700aa0a545ce8bb116a22b1c014852b09da01f469681c109fe31ac00c8076814b254c02a8ccc8117001c02a895312422544011894f0116199c27888f117462fd448187d10f9e03c46328ebb0cd20a3477288f91a3d022e4a78d1d000e01544a9892112a22f7c41d83f3199a022c1de80a512a201544a980cb077a0cb4011850d058e001c490816b18ca3aec23380ef1d9e365c42940a5961a032c047408b95962d9400581db005a0e045f5813518f6253c4a9800700aa0a540458e2b034232bc0e084ff0a3a2ec43a38cdf0d6e31ac63380a5195e253c579808b15c22d944a88c7b00aa2b2c5a88ebb158e077415d80c709a2125c0dd8561017d032e0038921129e232c3ae840f02d23b742eb809111d21c8c309868b0b39023e0118c651d76023c1d083b91aed02f63dc88ec80eb001c66f86bf00aa31ec65f894f038213fc635807518a2330c6de8ad118ce232c3ae8a550e763652052c83b11961d746218b5b0f9e0272048c921137206645c9408d92922d32014c80b00462c3c0144083811a1e42040cd1d158901de6618c5100eb34dc68e87470101015601180550cdd006600c800680ab01d40e5894f12a627644a8895300a901d60488951000e01d401180770802100c51f842680ef02444a8895300ee01d4052800700ee02444a88075147e020a052c0070ed2008c16382cb058a0afc1068a3f072e001c490802312aa2a7c0b58265025e329c465824b014a0cc4267894f013a15cc39a8b3d00063002052c023026e25a423d84108107133c19884c509be1324011895515ca05ac05e8241194e092c052845d08e2020c3cf40a58662133c011845f0f52020e20e83dd078e041c77280828033031c6af883b003102464a8805512a5023e465800680ef01dc4a9800709e101de4a880750046366c4a7875d181d01d603a807712a5020e5db812f061d01de011894f13b227fc4a7883b07e605a400388cb0eba1bf4490840f1b3235dc2eb86f50ae6203404e8a7f0d7101d64a8895300ab008c2338c65129e363c1988a250f4a080a020c6ff1951002e005802d83b626da011c953005a001c0208e790cd63334011876901b60af46624041805a254c0118769000e01045d187d10f9e0c2a020c95112aa054c00380230ed2010446589ee808301544aa80750046254c0168ccd10161714094824712a23aec0278265000e2484182897d093a11bc066813700821b7419a885511e501d60038971129e001c4a986fd0046015415e895512a23aec12388cb060e0c14180830312fa32c4621807504263b2440983350dfe1bd42cc8383093a108c4404075929e25444a9802d199a008c003897d1076261c6588c431afa11bc76483f3066a16640208c01197a04b4481886080ab25544a8802d12a6333400380230ed23b1475d808f01a501060c5805505be0b94667402d92a20cc426780070412010403b8e0f171a00b2020c20912a20cc426789550082054c016c00712fa261c76481f8804700b403a8951004501de4a8802280eb00b44a8804192aa3aec4b880068047253c011801f12a61d3475d812b144e0d5a016c00712e2254c0038041005a2e8c3e887cf08b2383a037c08319163b346e7402d80de024403b8951000e01d44a980410d6600b4465875d0662383c6d781711c3232941de8d651baa04c41d081cf191501be020806f00ed02464a9800700ee0104359894f11961d741988b331b5e05c470c8a9b077a12a4077407792a201040168331000e254c35988cb0eba1de47078ae91c322e345238077000e383c5c688cb0eba3864523863b012207b203bc0a50b32001c36088b30eba2ba470787791196253c4a988191292113c755880d08b2311c2de8839105a15e43658077091e1ab42d4837a814b19a4600828d11f2200a020c07512aa00b4003875d014a032c4a8815312fa1dac263846f1d92010426781cb0c760cc46458a0d07420f445be4041805a001c73c80f7008210e2065c0a5195e2b2c4278075173a11d45a8850f17822f7c5f5877d12aa00b40038cbf10161afc4a88ac702a625f4263808f1d92319c2cc89cf01960f5c66f80e316ca14ac03e8cb509fe31ac29880cd1a5a0512066c00707660cbc06640e387d6054c003897d1d921d744a984cf066204342de86690c622012047c95502a6001c4be8ec90b32202c3ae8953011e0fb464483dd1d560cd41e8810d1802291448184d309aa24840d28cf9074e371c1cc408f80ea25540a9800712fa3b242cc80cb19be131c63386bf195e) (ReplayFast.packedGroup 6 0x1c4ab8da70f3208943e787d1075e288c77c854c80bb092402e805b181a1e6407040cb800e255c1d082990862051c0a183cf05f9028e4908007011204ac0b0824912ae03640e480a3088631f40178d0a8147028c0998950814724840038089003a04ac042824909ce255c06c81c9019607ec4818161179e028c02189f9019e10fc432860101a624844ab847912a1034e55d8ab5074e39f2067c42d12a1032e003812b02c209244ab80cf01da04540658195005e31f406940d99242001c044801d025605841248cd1019e03b408a80cb00760652069c42d12a1032e22184410be1028e49080070112007409581610492139c0658cd1000e04ac0b0824912ae034c68c80a3088611040c98d07005e0332069c007039204ac0b0824912ae034c0b080070492110c2208abb085e039455a40d396d2064463e8ab502060d3a066c29f1569032e07480cf022a110c220842e817f13e41e940bd865a0f042868a6505ae0b5440789508123095405e408993f20224045c9550dee3a8c4c640899242001c4a8808904aa248c4ab84e7010a0f04196808b015a0f8c4a18b011aa205442e0812b0eba02c45c680bd0fc5022e04489f912aa254437b87311246248400389571226139c048808a817b11bc01d81888163001c4a8825512ae25fc5e78484812300ec4aa8a2b131a0954516819312de04ac09484670b32023c3ae86390c6e0cac78785b914fa175c39f408f806a0f04042825517ce306c0228a3107562d646b8408b9242001c04283c1065a27e44aa86f7131a010c2f6865e811327e409e407981b22e844a54045806a044a021c75d0112023c490800701160f1446f82c911ca255c48e891312a2234c022824914fa242475d863b0076054c649807907fa127c052818f008620ec2af80ef0e162e4434385670bde260a03cc50b13a501164908007011625444698089078a237c16486f7008a095401d809100f2029c0584091811e24844ab80070116237c1648089095e0ffc0ad8b8d14fa0f14472891d12262d0c0c78a6510761cc4385855f056e2e42022c95113f204f40458921000e0f0c4ab85eb0076095446986f701120f1446f8923059227e427387310a2628ac04880a7008a01fc1c78ca50cf60482048c92112ae001c2f5803b04aa022c46986f701120f1446f82c901222d0c03c80b08123023c49080070116234c31b89f90dee28ac53e89570bd600ec04488df0592239448e8913012216bc31585b50b56262c4198e251ae2173c000848f0abe07446ce40a5849200344458079014902ee4b18cf908d625ba058c1d1014b123c5df40919242001c01d808b01120f143b140899242001c04583c511be248c16488e512ae27e427380b714ee02c405a89550dee379470b89510852096401d85eb171a2a041a18b4300020a7c1438f11051e2a7409085ff0baa289c0448a62811f022c490895715222542045c8e510762002040cb8d17ad01be003801d16fe31a425b82c280a3250c4bf404f8782232201fc08504b61354100400992a200245488022801325444a78009000a06144a94013800a1f14003891f0bee164404487e9071a0d8a004c01312aa0ce41de8023058e253c4a989d9194a0022009c955000a253c4a986f7088d002600584cf00de008c2338c65000e001425d813702ba04c44fb8d8b0f4a0022005c005000e38dc00980230a122554002894f0cb2008c00985070a12002c0028835000e253c05d85771861004e002800702c6254400288350046001c4a78013007e0c6434c86ff0356254c2c9855d125630bc4f886130c2a16746408c190e220e7a01fc1cb000a008c028823f12a609940ac401392aa2544002803f0f8e004a01fc03f12a2004c4aa403f800a1f0c4aa800b000e253c2bb84591ab5004e00580050046001c4638c41152219fa005c0810046013c4aa8509000a001c4a7895108c600fc34c83250632100420186ff1732254c00988370b4210d4500800b1256164c526889f1186226c26785d1106227a46d5869f06621774578828f03ca0fc41b34083800a253c41b8588809f0204011804f0a12020c4a9404f800a008c4a8815701020afc2338b6d08fa253c4a9815903e2013c24e81370975020e5e1894e810300140b1800680f70f5c0f3401d803a254203bcdc1125e36f203ac03b156d015626e808103ad013637f82250436173c2d68a148083067c2db8616805b0b2c1e780ff0ab201ec07081010666349a014ccbf0d7e36ca010c03b049a2c3c1e7816b010a017c010818101c217845c8855f02de0e641998ab51ce60104039402180be1e643b140199d160e6200bc0050046001c106809f0b3e12f2009c0070dfa253c00580050b2620dc617892b004607bc24385db140e1bfc37a8b9104e23c5c13a881314fe13dc34f887d0ca21c0a005c6e700990016002800700aa0d044a94005800a001c011895300162544132804f1a0a015400988b711961d7420788ad0c6a175c0484013800e254c490800b004607cc0028951009e09940148c651d76341436e888f052e004c1d083eb01ba1dfc3c180831001004e465896c801701544a980cb129e254c02a800512a233340118c651d76091c005850d0cba166401184671076253c0038055057e1d744c38cb118863a944108813066a3ad42158669051e240c18f8b930aaa157444e8ce48017)))) (q (q (q (ReplayFast.packedGroup 6 0x37bc724405d8a3604fc01d8467051637cc631805d05b502f62858083016e0ce457f8849010a0f0426781cb183e1d4c639836b06c502e621e895281072544051800512a6164c003891f0a16008c0b581cb129e0ce426783bd017a028c05c802308fa254c0038005123e05ac4a783f30e6627fc2108def0976111c4cd8082817b0834399884307e6027c3e287e913fe0e340b3856500261fdc1cf83af0dc62b6c1198726817320dc00240a3814607cc01140a392a2142c0608265170a05940538714806703142838247019200cc5ae819b0fa5028600c8e7a812f1f4433888e8811300643f8406d8cce00643dc88e880d7119c5114055803a002a026c25904921b32023cd37142606dc02a848c803301ac04b8921000e022402389f900d6290c0678019004222dc3f186410c5a02144a881530492248c4ab84e7016e0f04051828f10c601340368769072a20ec1d6803b16620a2c6318c130bc21a4a036c4e7124624844ab808912a2006445b80470042001c05b804d065a0214021806b15420f042f6838713f2290c051828f1dde24744f78a7d090a02840038035005e01b41d040a197ce34a441d880d172216c43c28b1f1846241a04bc75d10762002036c007003a09245bf80d1023a2ad2035c019004222dc3f1862d1cd101363ae84850339011e0218ccc80332484003875d008601ac48188dd199a006441d8b091dde200200cc921000e0224273892312a21d7400c804d00d6240c46e8da7008e04ac4ab83a1126e02e423780d2808f001c00e81c7039202140a9824912ae2f3c05e8047090a289c1d08359026631a401780cd1299011e00e8085049207ec1c58b6f00da011c0178b0901c101ae4908007011200644a8804d13f2010c01084e7199a2a841e7800702a614fc03d875d012e054c1e7853f010a02841c58a2d040e11bc0358ebb0b3102861248c9506c60a3c08e81df156a2f3c1d387e310be0a9c73e4097800e02144ab87e3090a01ac04b8273051e217c15385d7074e0a2c55a4097800e255c51383a1025604cc1ac8abb157901ee2378091007625bc0ef82d280d7054c12480bd1cfe077c76b404d9242001c4fc8043199a00fa00cc92113f2010c0038ccd007e010c490808912a233340a980070492006405780b31b4e0cd41e7804d08de02441b48129126e0e641458272809b24840038089003a2e745a88b6708ea008449184e712a232fc02184891782255c00c809b17be2fac3be8ac716ca02ac5708dc300fa17a466683cf1b4e237419a80b719be02cc05786bf195e34741248d2f009a0ee45a3838b04e62ec4147887f1aa60abc6af8cd118ae06e40368d9306fa011c03d80c30afd01364908957124602244a88cbf00860084003801d173a2d445b3847509122f0400c809b17be2fac3be8ac716ca02ac5708dc300fa17a405b8cb1107633341e78da711ba337c04286bf195e34740a982491a5e289c1038bb110fe3aec1d08d4d006a02f473f812d051e0bb475a835d1c660e141c481771abe06e46c9807b0fba2fb454a858716761ba406a855f0b5a174a01fc3cf051a3b94050853e803302244a88ebb1242001c044801d173a2d445b384750042248c27389f912a232fc0218489178214a45638b6512ae333400c8ae11b86287414485251076021435f8caf1a3a054c1248d2f009a139c4fc89231242255c0038043011200844a8801910760074042875d14fa054c124891d122611bc4598091007624dc096825307160f3c59880e115e2024c085806b00e21a3c5c8803f1206290c269855d0a7e1f3c3e880bb155625e40bd8d00809b1f8c06583cf01a60ee45a3838b176221fc34a85e9009a197c751832d0bd901365ef8af50b8e357c0bf817504c206e41078d93009a0e2c042832d075209cc2f68097051e354c668404d99be32c403d80eb0099032e3f18937079e00ec06540d39242001c0218ccd124632fc044802112a20f3c4ab801d173a2d445b3847509122f042948ac716ca2b846e18a1d0512149441d80850d7e32bc68e8153049234bc1d08d4d006a2b245d880e110fe178459d8b910dfe1e042e88d7d18f61aec3448bed07ae2f2434a81c109fe147409d84931b7a031c5688d5f18ce102c5ef40cb803a02140a9824912de03840d98093021601c401f890309a6197c1b6401982a6092400c846f06d200ec1e780ff126d0066132880b06361d740a982490fc61214341865f0c72045c41385d71dbe2f9400c80fe814b005437b80a4817b00d40d8835881470f041ae405f821e0e7a016ca0315922ad446883a080432484003803b1242255c003808902c2032c02f80d3004202f441d8be7010a09241e08c630bc228cc58782c7172217442af848f126a304a010c921000e034c3ae805f01460224124804312ae3334042802101a61adc598402180762cc41e780e100420f3c01d802d062e1512010c83b16b6185c40085b90041034e02f80891242001c4ab8b0f0f31017e044892112ae017c4a84019806a00bc2cc8018819f00740e3829081970224490800712ae2c3c065879900be2542065c921000e0f3c04484e70146115c226844508a6143401d80cf01961d7412489571d2603fc41d86b70c2e2d6c40085b900431f3c674802112a1033e0448921000e00ec22284570a1a05844ab8085161e0f3c02e82f7019e1adc59840cf888a) (ReplayFast.packedGroup 6 0x5c3338039129e001c00280090c2233143e288371cda201c2d286d08073254402a808500ba133c4a980170dee199c01c804d079e0cc47608b2300d61f443e78075133a10a40788b7f0546020a03acc6500e901ae0128b7080bb23fc3dc8953002e199c00c88f4802f005c41d805c802f25444aa81cb002e001433784cf02d601ac0678ce680d7005c002833112e501763dc895500ba254c00c8801195a23fc47a401792aa27fc4aa805d002603043ae80168097032c1b1401380fe01540358013014e2b9c025407f800a002407b406b8026100414d40138026255405680d712a6199c4a88157014e02a41e7807f073204f403540d7800a002407b40ad8f72004c4aa804312a5004e4058012813f204c315408d803a002a03fc34b1e21013e1d38a20804b00944aa808d02c21f2401989530a1a02dc6cb804f12ae367c58d83350f72240c0158950809f0094046807f066a1ff43dc895502c21f240e381c9143e143405b8aff07c20f0453283bb010a254c00c8d9715ba1bfc429895106c6065c027838918fa118419d407f804a255404681610066254c00c850d016e365c4744025804a254203cc0e10bc2035a027c3c1147201fc783402592a6023412a8085078203940568055011a036c04283c101ca00d403c80dd00c628b4196804f0282133c760828f15ce00cc3338019013e09540ab86f7027a038c0c9846902fa03a419680db011a0374027828f078200cc333813d010a018c51684cf1d820504071846901ca00d412a8157032605f409680250e62000c526885f11f6238c2c388870dee199c00c875d050606f446a887310d621c415a8dd70bf503a64ab83f709c224c45478aa9112e167404740ad815a250a072c0db00aa023404283c101ba018c267809f04aa16642968b7e81bb037404680db07820cb42338b0d010a199c00c8853017a3b0451680e384aa055c3d28e2881bb02340428667003204f405b88e90f9e1f4407884d881b71ee4021409f811a0ca416b8953147220ec2af8b91078201fe05a802f04aa02147278c1a80f301e441b89531d6e133c046807f00aa021419c83c106be0a3c33386f7080a00cc39882b500323bcc36382a9027a0aac3e2875d11aa2034692881d0dd61bb437785330c1e130c2608bb911ee1bec713407f8eba31ca03cc07912a6006433382ab0dee1014152883714b631d475b803315221b1c4ab889f0dbd01e623382c7011a0f1401d82f5027e254c333825502ae02b403f8a27004a06540958eb700f200cc38e402584aa055c012812b17c5009609f8024811b001400487c5000e254c41b8733013e236c04683bd065a0e3465e8717139100260198008808723fc00c804280630e74044402b92a607240e3808502d609241e785591d9a2ad43cc80a90056280c018855f107603842f08b90813b1d74465809c81b305ac042855901f20a2c3cc8e4680830924118804100bd024645b809080b7241c048405780ae016c07040658dfe1bdc739404780ca34bc02340d3958e2542068c5ed02821f02062c1cb039a031447440cd89a608040a783628197050446440c58032254a061c843154902f6333808901ea17b2031c4cf06620d8a010c2490479005e25c80048027018c01089530eba001c4658033000a1f144a78733106a0b8c40483d1099e27fc1988013002d008603180211ca62542010c06313fe02f40e5883b00c614244ab820d12a205ac4a980210196030c062855d0c420332061c06312a6255c01080c3119635da066c7df04fe2792065c6ff0dee2642062c83b0501030e4a9855b10762e4413d883b12ae1d742c040c1839620ec28480c10ab625440b5895318ea06ac4c840c192ae247c39987c51076254c2c9816711b606bc38d84cf010a0cc41e78362817b00cc07b800480c7018c051c0330eba3b0a031c06300460074051846f116e00ec1e78ae7017a02cc3cc85371e2102f612783cf003a09243fa80850396198c26780e100e2046c198872b06c223240ea815f029e052c0a0850112de258c0e283a081472544011801d010a133c0518da7066a1cac57387988147008c1e7801d04921fd404281cb0cc6133c03180330eba08e428084f50662021c395836111922d5c0a78141150a0e8401b80e11076200408880bb1d0218b4734408386c62b246258b4a80c7018c0198d8280c7018c01184cf12a21d741988909114a11bc01d815305a625ba031c0330c7218dc5b885d68087199c47a403380ba00cc4a987b911fe199c02188f480bb020c46989508067020c00e81cb04920ce426783c1010a1fd40278363189605041d0805d010602f44a880330146020c1e0801d0492021405b87f50396133c19c83631896013c0a083a115921784285815312a628cc031893708de20ec3ae8d710fc62e44455858d1a021e143e78ca0817b234c4a8405d806e318a019c083003a072c12480b700ba00cc19c84cf0782198c04287f50432013c0498ba8806725441a2808312a6092405b81cb19ea099c130816b0a160b1c019831511a60eec05e8ac3099102f63d4879f08ba28fc63640338a16020c05b83bb12a609240e58cf504ce09840b588d301460f1418a803b0066029405d8775099101761638083003a09243fa80850782133c4a8816b0396017404180a3016e142c4a8895311a60ce457f8849017a0fdc4ab89210876)) (q (ReplayFast.packedGroup 6 0x6400788b50046129c4ab8e3f19fe1d2c46787e314fa00440068b61005e021405a82550782038460d83a7003618844748ed910a623c41b18ec100c623dc47d8a2d071a17cc019862d05de0632019c39f04fa01446b887590f3620941bb401b801e008c19a801b0066254c336866b0ea22c2401f83a700d60cb462a403f866a254c01981cd00462a8476f8332806700cc4a94037903e01aa019c335003223a200dc01b066a008c05980c506663b7c55089528037004c4aa400f801e0cd4196875d1076200200ace65021202ea007c023007602141e78255002a038400781cd0012254c00c801312aa214c0e3872b0f31005600781cd0012254c00c8023006e00fc04283cf00261d7447488f110a63b644aa87cf0fa2018c5ff80cf0e561e644838095156a254469381a9126d003e0048953003200cc0118037007e095404283cf0076033400a800d001e004402e804116862a04064804f004e399408483a1012601c404a8cd10526240c4298039025a02246a98d970036399c4aa846f122e05340c6404180460f3c019808500120174008800f074e0954066803f006e00ec009875d00a62554673890300c61e640438e6502120e842e3895100b205fc3bb883b1d92016c40087e312de1f3c453401592a600240118255010a0f3c01d80410092254c0208015006e002401f8023079e004c4aa80af00f639cc24786ff01ce3b945568d7080930384057804880bb008c12a803b01c202cc024c01312a90106011803304aa0f3c04280cd007e002400c803700c2022447889550cda017403687010b8e010427d817f023200fc011803704aa0f3c01d8b0d1cca016c02480010732254467c8c0c8083008c036801911e219ac3368395011225545508085079e014c3e78ee50a8a2ab4020826f10762e4202ec08912aa008c12a803b01c2308402e80ab196220ec02985ad1945012602480bb12a101b60448955079e02ac41d80530aba2e447728aac80cf0cd4139405b88d636e201bc95312a20024095803f004609540d68c33116e00dc4848955116e1f8c062862d1cd100de1ea8036807f00fc4a8404f851a3b44033403f82a6255400980088063006405e4013802601b44a9401392a6016c233808b000a095401d807f12ae2c3c04283cf0032199c050803101ea025c42980bd007e1f3c7608459009e006404580050cce00fc1e78085017a214c07a803100fe255c02d8b0f074e004c4a8404f80de0ebc4a88157145a004c0ca800d009e04ac06c40139d82119c12a803b010a055c03a8a2d181a06541cc812b002601dc37b842880b7022c002875d079e24244a8808d0306061c1d38639170e016c237812b02520ccc77289530032199c4298ec1126e056a046c08f08de02344a9408f811e1f3c323807f12ae25440458005079e023c3e887cf08b20cd47728909007609540c4812b0122254401d8255031204ac4a9801902b6214c7778936812332c44a980850032056c6248853013616e42a4408f8142254a03fc75d011e009403f875d011600141e78d8316e20cd4048808b000a1d7451f88cb1c3200946c18b71066a32c412a803b08b625445ca8c6518021acc4a940918122326c4a84091947e00ec465875d1c3209545ca896f12763b043598952811f2cb457485d70142254a03fc75d00fe22d434184990bae007a046c0190fc6028404b87cf08b101fe41d802500fe1d7433b85f51d46022c0028d8b12ae2cc404d8a9d12a5022e3e28b4112a5020e55685ad01a901fe0c381d903c620fa03dc0af002a222a016c00b005901de05780a4802f005c4aa405f9ac2017a037c019103501ae530894e80c702140684045808a253a02ec24918c5014e00c81a480730cd401c402180422552026c00b18bd012e03b80c680370bdc00d82f88087217c15784c080730a3c3ea8cbc806f0064478866b1cd22a8201ac9550f9202dc12485c70232337427d817f010a0f040058599070a0e241b8841d006e254405d8ec908d60bdc17e864b051e0d4c4ab81fd08e605f421b8490803b2d9402a8b9d09ad002e00e800a80670074005401f801202844a9401b851e38e200bc02302a60082004c009002e028c4aa401780121ee40218952801300240118085099e0cc400b803300961d744a880350036007c09580910fc6346c5c680b0806b0024011808d099e02145a482550662005c019804b00271cac01d8012806700241e78022802f002401183cf011a00240118085099e0cc41b1804d10761d7412a8b49006612ac0e5895312aa04f40ad86f70e62022c31b863912a22e342eb838d00f6203400b89530dee199c00c85930f8a0aac20280c30549005e68d85b912ae306c047806f002d00ce04680090046133c1988085009609545bf8363189623240268039011a00240118085099e0cc4395804b04aa2dfc1b18c4b074200d4671812d16922324147804d0eba29f441d80331502255471080e10246254402c802700a611bc0bc885f11560e4c4718cff119e203404f86b480a702340048023010a133c198804b04aa2dfc1b18c4b074200d45a4872b15020384019805312a62e340ad40399886238c4a8803906aa11bc49b808b12a501364738c430066255433389528073008c48488b712aa09241aa401792aa0024011808512a6056c2cc863700c6175c584401398122fa2004c01312a6) (ReplayFast.packedGroup 5 0x19c1cd828b002a003200fc0050f72334c000400f800a1ee40008cd300361ee4000816b0f8a002419a8005025204ac0428001079e3194007859903be3ab45d6401d804a1ee4000401b8012255200bc005010a0f3c4298ecc802700141e783350f723b92002c00512a500260048012800f00246664005801200143e28007123e008c4748cad004a3312008c07b0731003e0ab8005010a00ec7698c65134d00363cc8003810a0f3c07040018012000400989548003008c01d8017001e004400d800d025a04a401188b50ea625140408001000602140ef872a802f003c0118753005e003c0058ef10046006c00688b50ea62514040801100021f4422c8951002e09545d8803100162e74069800f03a62d445b28ae11b8621fc3e286bf197e32bc00e848917823bc4011801b001a22d43a989450102004400087d108b22f7c5f5877d00fa17a41eb812d0252000c095895119fe347412a8085016e337c40b801f079e008a00fc029145a166400f8023016e19dc007401f808a035401385970dfe089400f8c7b187e1e042e740318b8e098413383cf001e074c4a88753010222d40118255010a006c0668029145a0e1402d818c805f2c240178da7004500be63f8762805317b401c8d52803f008c0428caf069213fc63580470052012c6af8bc703d61caa001c9510ea6020477888b5004609540428ab507321e641d6807308b2123c00b85c712a61bfc00c801f00060bb44fd80530566345c20a85e70f7a037a00fc01900462c2447480790c42345c20a400392a6006413382610dfe123c0058255010a240c47b88fb03fe238467586910d52085c70484150b9601e41a8883d07de0f22000c129025604b44a88cff0016095404281e303b2061c00087130e9e1f3c57e8ab507321e640be82eb10d2240c0ff807312ae123c0348b0900c6038451383a1004e000c59d81a701721bfc09b861a8023003c77888b5001600340118255003e2ad41ea80110046003400f8ab504aa0f54007875301023bc445a828f10be1904177848a802300440f181d9030e1c4c0298afd1cfa0abc32086c50ce619d4260401f80020a2c008c953001e25443a980810046095400d8011032628b41e78cbc802300643a9890703a619b4474400d8046003c006801312aa02cc75f83d1006d00364a88953001e008c45a87e300aa02141d3801b0066078c0ec87130062003c019871303b2078c45a80230fc600440068b61005e0e9c12a801b145a00fc011808504aa0f0405a8011001a2d8400c8055005e038448187c10f9e007c47481cd16fe0b8401a403f9be2190457e4031878217b40188afd0c8213a430680428067))) (q (q (ReplayFast.packedGroup 3 0x1ee4000816b0012003c55a802104920cd40058085079e0334009895306c2021c4d381fd10760e1475980150006019411c8079003e009c02c85d10896069c24780990021007e0028085156a01340b58009079e09240018e73005a015c08d82670d6e29e200ac005003a20ec00d8013079e02143e8824912a61e641d785d71ac2157440280831721003e002801b0f7200040b5800b010a1f3c19a824912a600641d380b30c42214c0078b7f05960b3a007c00512a60e9c00c87b900361f3c310885300020cd4015400d8f72000400d800f0a06007c0958129000a1ee400080bf02d6021419a8249079e004c632803b1a4e) (ReplayFast.packedGroup 2 0x20ec007800880170014001800f00361ee40058085066a09244a98019002e2ad44298b7e80131e641cc80651281000e002801d0012006c3dc800102d6000c0e6802100260f3c04287cf12a619ac310800d0fa2092441d875f0aba20145c88083007a229c02f40038f720cd44a98019002e214c002801b003a)) (q (ReplayFast.packedGroup 1 0x1f443e78003000a2c3c04e89568007000c3dc8001001607343e7800d0fa2049c51e809d12ad001600287cf12a6002c310801b0f7200040b581cd0aba) (ReplayFast.packedGroup 0 0x2000c621400192a6009400380008007254400687b90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808240800800000004000840000000000001000a020000060200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808240800800000004000840000000000001000a020000060200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808240800800000004000840000000000001000a020000060200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 77, 85, 87, 100, 154, 159, 174, 207, 219, 226, 229, 235, 243, 250] 0x40808240800800000004000840000000000001000a020000060200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
