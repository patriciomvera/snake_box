import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be33c6388f)) (.fork (leaf 0xc217c2b81f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x15222414809)) (.fork (leaf 0x1762744d893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xf21d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc6d8623e)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43582d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17e2ec578ab)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea15422815) (leaf 0x12781e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1bc33863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xba15426845)) (.fork (leaf 0x15629451883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd5da4246)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb6565234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x16625449883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xee5d53a8)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c64851)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e434839) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xce595242)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13783e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac678cb)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe75c738c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61b43584b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x2022043f861) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b1360)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbf57723a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12d82a)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21dc39857) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x13683c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13a2444688b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe45c124e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021fc3d83f) (leaf 0x142854))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd95ab248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61d439863) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba56d236)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e470881)) (.fork (leaf 0x1aa2644a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf25dd256)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844e899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd1d9c336)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb255d2b8)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14224447889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeadce252)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17a2ec4e89b)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c4768e9)) (.fork (leaf 0x18624c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61cc29833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xc357f23c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xfadee25c)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be33c4784f)) (.fork (leaf 0xbe16c2781f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ea1d439835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646a899)) (.fork (leaf 0x1da1b43584d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19623c45883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe2dbe37a)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x104a07) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124898)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8569236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a62cc49883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf05d9256)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619c31843) (leaf 0x131832))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x15a29416825)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x122894)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be36c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x10d18f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1298a2)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ba3344e88d)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x12622c41803) (leaf 0x145683504))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdd5b3364)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1141df)) (.fork (leaf 0xf61cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc157b2f4)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf85e925a)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021842e859) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2844e895) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13f84e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x121812)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1101d9)) (.fork (leaf 0xde1ac3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1a233c668cb)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe65c5250)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61bc3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xde1ac33863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdb5af24a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61d439833) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbd5732e4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x87)) (.fork (leaf 0x1aa25449815) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf45e1258)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c22844e891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x123896)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x10616f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb4561234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16228448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xecdd2254)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19224444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe05b924c)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc4d82302)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x14620c11803)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfbdf03de)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e31c4784f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc758730c)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1722dc5a8b3)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13623c45883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe25bd24e)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c31847) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x1662ac51883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x102a03) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c437831) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11b806)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023f4768dd)) (.fork (leaf 0x1a625c49883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12b826)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a233c48851)) (.fork (leaf 0xd619c31843) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c728a9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcf597242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe7dc838e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x134838))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de39c678af)) (.fork (leaf 0x20220438861) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdcdb2362)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61cc31853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc05792f0)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x6a054)) (.fork (leaf 0x10f195) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf75e725a)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 12 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1be17c2781f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde14427847) (leaf 0xcb58f240)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de39c678c7)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19a2744688b) (leaf 0x14685c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1288a0)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12581a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbc5712e0)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x85)) (.fork (leaf 0x1aa2744a893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12c8a8)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635469853)) (.fork (leaf 0x105163) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1422744c821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x10116f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12a824)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61ac2582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1da394568a5)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13224444809) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdfdb824c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xc3d802fe)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x11620c05803)) (.fork (leaf 0x1422644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfb5ef3dc)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xbe15c2781f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d81b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1d42a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1b42682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1962ac45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe3dc024e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea35469895)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd85a9248)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1d439863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb956b236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13a2644a893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf15db256)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469893)) (.fork (leaf 0xe61ac31843) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd159b244)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb155b2b4)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x11318f) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c63897)) (.fork (leaf 0x1d61bc3582b) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba3544e895)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c5786f)) (.fork (leaf 0x18622c41803) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12689c)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec39833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e88c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2402803004003004)) (.fork (leaf 0x13225c4a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf95eb25a)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1021842c821) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2744a81d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43a859) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xcd593242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1be3746d85b)) (.fork (leaf 0x1de1bc35867) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2444788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe6dc6250)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61b43584b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf61cc35863)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x2022043f87d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11d80a)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x4f01e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf55e3258)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1bc33863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822844e821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd4da2246)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x108a0f) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb5563234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023e4748d9)) (.fork (leaf 0x12e25449883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeddd4254)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2ec568ab)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe0dba24c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11f88e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfcdf225c)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be33c6384f)) (.fork (leaf 0xc217c2781f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x19222424809)) (.fork (leaf 0x1b62744d893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1d439855) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc758723e)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43584d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de3ac578ab)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13623445883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12789e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbe15c27847)) (.fork (leaf 0x16629451883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c437851) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb6d66234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x110a1f)) (.fork (leaf 0x13625c49883) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xeedd63aa)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234467891)) (.fork (leaf 0xe61ac33863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2744681d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e42c839) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xced96242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c698cb)) (.fork (leaf 0xde1ac2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe7dc8250)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c63857)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2022043f841) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61dc39853) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xbfd782ee)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x6704e)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12d8aa)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe17c2781f) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646a859)) (.fork (leaf 0xe21bc3582f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1be35c678c7)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744688b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x128820)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd9dac248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61d439853) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbbd702de)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5)) (.fork (leaf 0x16a2744a893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12c828)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0x103163) (leaf 0x106605262))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844e899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d632c5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd259d338)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16224447889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xeb5cf252)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba36c4e89b)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4768b1)) (.fork (leaf 0x18628c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xea15429845) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xc357f2fc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfb5ef25c)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d81b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21d42a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b42682d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x17e2ec5b8b3)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15626c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235469855)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xde1ac2784b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394668ad)) (.fork (leaf 0x10817b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb8d6a236)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf0dda256)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619c31823) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd0d9a244)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b634c6589b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb0d5a2b2)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x11218f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe95cb252)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de33c5788f)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14622c41803) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12681c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x116a2b)) (.fork (leaf 0x1e61ec39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11e80c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf8dea25a)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021842e851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x106a0b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x121892)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3746d8cb)) (.fork (leaf 0xde1ac3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba36c668cb)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10e18d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe65c5388)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xee1cc33863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdbdb024a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61dc39863) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbdd742e6)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x4e01c)) (.fork (leaf 0x1aa2744c895) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf4de2258)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227448821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd45a1246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x10716f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x112a23)) (.fork (leaf 0x1a22c448889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xed5d3254)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13583a))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1622bc568ab)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e634c59873)) (.fork (leaf 0x15226444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe05b9370)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x11f80e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x18620c21803)) (.fork (leaf 0x1722844c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfc5f13e0)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de37c6784f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1cc2a835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc7d8830e)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646a8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17a2ec5a8b3)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15623c45883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe2dbe24e)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1bc33847) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xee19c2b847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x10317b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe214426849) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c428831) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb7d68236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f4768bd)) (.fork (leaf 0x16626c49883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12b8a6)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619c31823) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x122814)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be36c6b8d3)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x129822)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf61bc3582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a453889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x20220430841) (leaf 0x145683286))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdd5b324a)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1e61ec39863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc0d7a2f2)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x79072)) (.fork (leaf 0x16e2644b893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf7de825a)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021842f851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xea1541a815)) (.fork (leaf 0x13a26c4a81d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc33857) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xcbd9031e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xe21bc2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2344580d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe5dc4250)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21e434867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc548a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021fc3783f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12589a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0xea1cc31853) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbcd722e2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf3de0258)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433827) (leaf 0x107607262))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822844e891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x123816)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10416f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16224446889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12a8a4)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ec3584b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10413f) (leaf 0x1de39c578a7)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15224444809) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc4581300)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfbdf025c)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe17c2b81f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x420740c815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3a473867)) (.fork (leaf 0xf21dc39867) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235464859)) (.fork (leaf 0x1da1b42682d) (leaf 0x115623444))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba354668c5)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea35469855)) (.fork (leaf 0x1ce1dc33827) (leaf 0x133836))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd8daa248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb9d6c236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2644a893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf1ddc256)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac31823) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd1d9c244)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x138840))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb1d5c2b6)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x11518f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61ec35863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee35c5b897)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x114a27)) (.fork (leaf 0x14624c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc2d7e23c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12e8ac)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c66851)) (.fork (leaf 0x10218428821) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e434859) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xcdd94242)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1bc3584f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1be36c678cb)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e2444788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe6dc638a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3ac678af)) (.fork (leaf 0x2022043f879) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdc5b124a)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee1cc31853) (leaf 0x128649276))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11d88a)) (leaf 0x1161b1))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x5b036)) (.fork (leaf 0x1aa2744a815) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xf5de4258)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c69893)) (.fork (leaf 0xde19c31847) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x20230440841)) (.fork (leaf 0x1c22844e821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd55a3246)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10c16f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13625449883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee5d5254)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21b43584d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac568ab)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe0dba372)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc658523e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfcdf23e2)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15764d685598cc61c222a8c8450aa1155e37d86f905251556343893a8aa719fc49f455190860a4a124c21b04920a5a2a7c6b314f61ad229cc23d13c108e611c89e08a5f212437d86030b95149641e88e11179148e4ef86f5135a1c22290c8470525147e1978a450655147637a89e68a270b14292424393c209ac121450f84862782278c4f713cd13a616a82cf0521138e15086ef0c96191a26cc9e1049a077411f44d38cbe1aca264c2a10c961a0c32344c7848628ec11e44c587820ef414a44c39306279a260c9e10a7a079c0c08238896326ac4f344af8c56276a24fc8dd11c627ca24ec62f13b5126e32f86468913044c08a829489030db41b5829088ef276c1fb808301d1119e1b1836105211056204841508cb209c45c445d866a0cec14a44599cae399a1b2c3651991115e1b28cc688ab0d94662445386ca330a164c2c917bd112e1648bdc888f0b245ed444385922f6221fc2c917ad0b8e1718bd0887b0b8c5e7443785c62f3221ac2e3179510ce1718bc885cf0b9c5d9443185ce2ec220fc2e7175d10761738bac88370b9c5d5441980162e8a20bc34d16a10fee1a68b4e87c70d345a643e1869a2d2a1efc1d3165d0d161a28b1e87b70d1458e4347868e2c421a7c347161d0c6e580834f06362bca1cfc34f15dd0e5e4ec87b2872b27642d3438393aa16621bec8b5153e22e21bac7af12250dce206810486e320f447088b286df126415e8326821304244ee436999b6337415f4365997a000465f434993be09c4331870a8687020c03d4341860e01441874325964e2ca404842e7974e0a845d442e3978a19945e342cb976a28a45db417397c205cc5f142c997a60ac45ea40d38c16034c4f041e3972a2e4c5b58a2516d9002e0058b831721002e1b281e3069a2d4c19f8b4506922cd41a28b2505c60b2c173832506820b240058e651cc62ad2005c00b15850b261648ad086830d0456d4325864a2ba2173c2e715f10b2e1658b0885c70d0c58b41e3869a0cfc0e98345068e2d9c5b48b5516ae2d445a08b43166e2cc458f8b1106d20c6c1718af115e62bb457081e315bd0da65808afb01fa27721b2c34d067e074c5be8b7f16d62db41a88b6316a22d0c5978b27142a2ca21a8cb6d16d62d5450f8b56869f0d3c56e829915bd0d3e1718ae0869b2d1c1568b48867f074c1a48b3283a70d341a7833f06360b8c5818b0515fa2bc45798aed15c2074c56f434f868e2c4a1a6c34516410d261a4834706862c521a4c34516450d1e585800316190d1658c829b16350d0e165833f160d0b2e17382cb15ed0b9e19282e715cd0c961a0832515b10d061a083431cc63984559434380162b021a0c2c9159d0cfe165831b15e90b2e17382cb15c90b9e19282e715ad0c96192833f1cc2397c558433f80162afa192c2c915990c6e16582e315c50b2e17382cb15a90b9e173831b1cbe3974557431b80162af2173c2c915950b8e1658ad305c60b9c72d8e5915550b9e0058ab885c70b2456342cb85960b8c72e8e5b15590b8e0058aba85972b24164c9d71589002e4e98ab680130024532800a858f0024531800a858b0024530800a8587002452f800a8583002452b800a800f002451f800a800b00145018006856300145008006855b00144ff8006800700144fe8006800300044fd8002854300044fc8002853700044fb8002853300044fa8002852f27644ea89ee852b275c4e989ec852727544ec89ea8523274c4eb89e8851f271c005428b938a002a144c97300150a1e4b8800a850b23bc00542838f76001a140c787000509fe3c1800284f31dec00542778ef2002a136c675000d098e339800684c319c400342498cde001a111c66b000d087e3218002843b1904001421b8bf6001a10cc5f5000d083e2f8800683f717bc00341f98b92000a0fbc5c5000507d62da800683e716cc00341eb8b12000a0f1c5830005074e2c08002836b001c2bf80048367001c2be80048363001c2bc8004834f000c2b980008347000c2b880008343000c2b78000833f000c2b68000831f000c2b5800082c3000c2b4800082bf00242b2800a82bb00242b1800a82b700242b0800a82b300242af800a82af00242ae800a82ab155c00441538aa600220a8c551001104e62a78008826f148c00441358a420022099c51f001104c62628008825b130c004411d89820022088c41b0011043e165800482070b2400240fb858e001207cc29b000103de14c800081cb0a4c00040e38522000206fc28f0001036e144800881b30a1c00440b5850a0022059c283001102c613f8008815f058400240ad82ba0012055c15b000902a60ac8004814f055c00240a582aa0012051c153000902860a88004813f04dc000409d826a0002047c131000101e6059800480ef02c40024075815e0012039c0ad000901be055800480db02a4002406b814e0012034c0a50009019e051800480cb0284002406380f20002030c0770001017e03a800080bb01bc002405b80da001202cc06b000901460348004808f019c002404380c20012015c05f000900a602e8004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x18b467844378c5633fa21ac435086e0da467044378c5a33ba21ac62b19f90d961b284350ca232b221ac62f1975107622b841d0ca232aa20ec62f19710f8622a83e10ca232a21f0c62f196d0f6e22983db0ca2329a1edc62f19690e7e1cf8447068e2ef421b439f82e62fa21a7c34f088610d420e8bba869f05cc5f3432587c217fc19283db069e0e7c31846ef8c9e1bbc14644119b2a0fe46cb4189882227720c3c187031202b42de471380021f5c3d487888ba327840b884d28b970a6c2e885ca80f70a6c040807a8be724ec25545e1800217ca2bfc2a10afd16d62f089e68b67247c49085b50b651c46160888911e516364ed86010b1914be14d852e84eb09c413a449b8542126a387c3b3148e0ed22fdc0c9053602641ac81db0bf50ec6039806507611c36033807707611c2e1db8a19076118a64ed862914da127227ec197144e066227bc9e709fa28ec27b44fb89f6279a279c4f313cd1c2627e89e68e071c444ef47018e1e277a36cc70b13bd15360008788858f0b1c2a640ed81da276a313c62713b51b5631489da8da31d144f046cd8e8227820a6c66513ae053214ec001053904ee150813a88430b042104677856219da365c29b00f5039e07389da81e303c44ed40e981d2276a075c0eb13b503be07789da8c8f0a6401642cd800a0b32038c00300e10a361508646800f001c14646c9858e2722363c98113cd1b164c189e6801300244e746c392fa279a360c74713c11af64c289e68d6f25fc4f34107820e2772082c10513b913d627a89e6847f08fc4f0424184822782263c4c713c11ac614d85ca8d5f1d244f0455b8e86278220fc73f13c10f8e004855a868f107c1f18b9d172a2e4c35783e3173a078c5cf89dd17062e1c5b8834716aa034c5ab46af93b6046c4ee43e397060f8a356c9e10e822a043a246a7919618241be46a585ca0ba414846a393ce26b437a85ec8d3f033c06582908d3b22cc54d88b88d13304c3648c148217042c4ee468592ae1a0e49d8a9d126918c63188afe87c70f8c5c546218c4238aa33ac6211c510c961928b2a8bff17fc59d4673807601741844671894e12544f8466f9c0a2564703433d9a5e0cf4698435f85360d7c2fd466d98ca1c74633466b98ca1c84633466991a2162c45a87d3052503ee18380fb0611199e36b81d1052e195600282948ca3328c1388ca08c9734bc40f8d308c931c244ef464593b603a450d80e68c870c3c503830a8c830d4c1f483908c73034429f82448c6f257c2e389348c2b276c0788a0701d9166e4f08171049609022c7c4a302d211f22b3c9c10b3509c63ba89e104e22772269c9e104a2160a11dc9e104a208ec20cc1e903ce0a421fdc56713cd0f7e33186b286a305c42c1434d92ae134a19fc14504b20652173c6990d360a4a171c2990b1d0b2e34a868d05250b26419882f0525074e1df83bb13e1037645b8aa31165002e165863705920b8c1a28bc305ce0fec1ef800b03a60cfc1a68ba3174a0d4420c8b5716aa2e545c98b271652037430a89da88332cbc5a1841916aa2e4c59b80f513b910665a88b3f169e2d945bc8b8317190f7e1ef8b5f0832078c5ba43fb8832078c1fd8b79171e002c5d2463782e62fb2165cbff17fa18dc1658bee8c6f0d145df843d089610c60b98bea868b10c431b83e3171e0d141fd8b7a8c6f2e841f18b8317150f8e1a28b7716ea0d441a3c31b16b50d1618d83df16c10c6e1f186370c720d141a38631063518e61928b2c8c6f17fc59e463193ba2bec02b8afc8c5f32bc0038cb08c5b33a40028cea8c5733dc3f28cf88c4b27746d184111b41188e6fd848f1bf9188671385091c49187672382c71c91105e72780091ca10fee1ef8b65082e17fc19f8b4087bf0fec30e832507bd18762ff8b3e82e72f840b989e10d3a2f8a30bc9df0cc61dbc388460b93ce155c290897c8bff2cdc04d8b388bfb2e4c5ca863b0c6a0a5a291c9df0cc61dbc29145fb810a01ea2fcc35505460e422fbc9e71306261442385568beb0a5c15682948be70ad4172829c8be3279c41885e08bdf2424548890a8bdb279c4be8aa51305179649b8a83127913e627c89e68bc7279c4d5897c8a13264428489e68bc326344c245df88fe120c4f845dd8ea61d5c4ed803d01d5176631689da8baf05a42e6c1430376066a2e4c489052a00e407945c78fb21f7c14945c58182030c14845c3885e10b414845c1865a0cc450589dc8b7f001409b8135059916f622e83088b7708ec1228a3d0e9516e63ac875b13b60fdc2dbc08d01d116d631b863913e516ce4928921123e248c14b86310c6627ca2d8cde1124e378a2d6c45d065d169e1008a11040916964f0826b02ca131a2ccc6a7033228b40c9459791be23944f9458d8baa189a290c8490a41162e42387cd1169162630188491169161e60c8c2e821b04344ee45858b9a14ba2c1c23b13c1160648a8a95123115fe32686468587383c1618e10878735cc1e18d748afb0d5c27b409b813627722bdcd4d1abd15e66d682c11b5d15de4af893e8ad738c42b54575884613ca2b9ca5109f515c638989de8adf1e8c14b456d89460caa2b0c5611c7515ae2b08e388ad3248448f89f289c719e432f84e28acf13f451c84f2847b278411e8a37047115762ae89de8acb141c27c4559936e15622b1c6091171158671a82c51c6d157e37f86fd0525)) (q (ReplayFast.packedGroup 6 0x319410b8c66878f0f1c1e789f091370cec01c830c9133255c49d42d785ae0b74148489793ce1bd44d786c2912b146437a89de912727840b584d29123277c4d686630e050d3e6a983c3069d223e3de8580911b16c46f3488b866e0ce44f845b793b600f41fb85b691130cf469d48878ac219442b5887e910b1b64542864891070b9c49a4881928e24f2391c759011a276a005c4590e46002c4288c0080170e7c0054459976a05145db432588b20104192487f9c8a105a43ec0bb02de21a243dc1711027126423e470d8d122fba022c16f006100be022802f0c8d0ec64f080bb102503c61d8870d01e121e64d6898690ef0acc439c3bd0e15046e5ca811b17250a0e141891890d70fac1f240c7818e031445a44c9852619842644869809e00c6018864690cb1ebc48e486193c205f442fc26b04790ade15b829c90b700d4323407d812a01f2141c283122521664f0825102e214e2218cd491aba35ac2184857935a38ba3c5c78b0a991c96632872518cd0d3e6ab831b9ace35e20f1c31b03c60d3a17cc2dd05ae208a17bc2f705f2065201fc459007e0c9242acd3710a7343469148519826070c60a43d39ae60f4c6ba42638cb2246413186ba909f371c6ea471b87be198c38d484b98261b5c60a48459876310a130c9df0cae1aec130857090870afc1db484193be195c38182610d75209610782968e5304544ee412b98ca1ca463340078256001a411c1d903b60a42410cc130d9e305240fc66312ae0f7c38dc1f30d7510c63ad87830ec236343b1844708611c5638a871a903b0a34149481b93ba09ac082471b8e3627ca40ccd6b1af901f603e86ca902f332c1538ccc85730ae414e444b92ae0f7a218c7751b7e10c46e58dd91bcd10c63bf86250ac21944218856b0895204e40989e0902b2574004481384a21692408cc4318b109b62e986b0847f278411c8a2d047d088e13682230e05203e4f381dd101b141c27a48018d2e134a3ffc7590fd91ff600181d10db51fde46288d30ad11fce4a7894112791fc6243803d060d1fbe14987cb05c5146628b85190d851fb633d874a8fd71a4c0b8841e8fd3107c53e86d08fcf25941ef45958b2a0b8a3ecc09d03fd1f5612e824b0da11f3e1a084c48f971a3c34582928f8b05b414847c3880e02f41f2478d8d22257c49a46818d3e1e322bfc6810afd1f0632982968f231e442a647bf8ea21a1c3a547018ae229e438047bd9246249414b47bb837e1ee601d84fc8f6f285c1c747b58a0e142435b47b38d0e252449f47b18f261c4a2dbc9db04b216da3d5c2a305391e9e15d829c8f3f279c28381e509f11e76283808507111e6e215842905211e5e0c98a2b03291e560dd81bf05291e3e068878d880e0f923c4c259028206523c3c9e7131a1ada07dc0fb0612065402d813d05290bb6019817f0c8d0bae17582ed05211e1613f89128f0735f41e1478193c219ec3a886c08ecf27843478611083d1c864ed80f1142603aa38ecd551ac91b766998d468ccf342468f44359a1234921edc3db086918c66358c808c5f31ac643443f887e3152316cc3f18a918ae61f8c5a886710cc617417382e6302a311cbf3181518760b98c048bff2fcc60245af8b5e18bc63645af887e18b462b443f887e18ac620443f8866188c6184433883610fc60d441b82e610cc60343438536004c233834282e7106c0b98bf4805b003c0068299009e13a401645858d9e072433345498536179c2c2454591d616ba28dc9bb0f6912f64e0876684fb270436e427b84fa09ea25dc4bd0975053e28d814e896f152425b41d78a8a075a18dc31b0e410d3e18d8b87069e18745cd441b8636106c2ff8b888c4318c431042c385861c723bfc6310e391df66ef8dec8ef737746f647799bbe37aa3bacddd1bd51dc66e08dd08ec737046e747619b22114a3adcd711b051d566b88d808e9b35bc6c047499a9a35823a3cd4f1ac11d166958d3e8e8734b469f47419a5a350239fc3691a290d9664683648e67323c1b2473198c231da397cc6318f11cb661b8c4a8e4f30e4626400b8016309a391c00b18491c865c3841a86371c8418d8b5c8e432d645b944179c7e105a225ce3d082d10f671f8e42886338f47214345868a303a1cfc3451819002e1a2800b18210d1e1cf8bf6868b1c84218844b087a0d1c1a28bc08e430e7c5fd471f873e2fe220bce41082d158671985608c43388c310471d9c42188233ace1f0ce9194670e8674858737e416146319bee0b0a22bcdf508ad18966f9845688ab37c422a44539b3e114a223cd9d088d15e66cd85790c4a369a2bcc5791b650da666c83688887335c221443799aa10da21accd108690d9664f8364883b327420e43e199360f821edcc9707b518be629862d987a18ae6168623982e10fe601843382e62fc220dcb99069d05ce30e8173087e10cc5dc8b97083505ce0b98be48c3b2e142ffcb5916dd0c96576832488b32bac192441788b2105c30e8e4c882f105c72a445988b217fc30e8e4a8bff105c72942c3858638343118e0285870b0c70b445788ae382c3118e0088af0b0c70a445588aa38243118dfe88ab0b0c709445388a618946d544538af236da223c4470c4a36a2223c5791b690da6223845306d2339a229c62d19e9111e3158d028887110c223836919c9111e3168cf2888718ac6804437886e110c1b48ce28887) (q (ReplayFast.packedGroup 6 0x245649187a51229275e141829693ab20a43d689a693a71e9440f829693a309c440f49cf83ba093410149cd8dce242a4e5c53f12e927262c882e2881310241f244c98342063c37184c888cb232c23240d38192033414840bf817e034c4ed473f8e7e1d8a4e3c9e10ede1f8c3488074806302e40b38030918b106c462858710a230024e2c14108cd01960328069040518564ed80870c291f5e3eb87dd10fd270e4aa87b2938335e44dfc8c31b1215e24dec759136901d643f841e80e701cc03c820280db01b403a8202932f276c2578a670bb1223634387590e9621fe37986f10525047e5ca8b93023e27723becdc31b8e376c3be877f0ac221fc2b58651111a1892364c9970d9126ee4f0825d136b156c54586cc93531f6c4ba49a78f2615324d0cd2f149a34c24cec7e105cd266602a810689f7279c27a8a5309f5265634c893493230674504819a9317278420f8a710d81262634689571275261637285eb04d90dd64aa83748ba7180c2e986e512d9260e0b5816f052103b607689da9303255c4bec2cb126925e6087829492ef07fc03782048c1b277c627866d18b231ba0ccc60d033114961b88a730a4925d645e8a731165100e445840281cf276c01e825901cd25ce28384fe8ab315644ef4971907620fc149496f8fc220ec45a496d907e17ac358466b98ca319c335872b13e50d861b0896b85460b3c15b49678306003417080331299258663a8c4f18b125761208a1d0471256e3de891892b30cb4521832a929f0334323494d85221714323467d8b4619f42c982e292971c940958296928720c449cc8cb116924ce064892e90af215c4ef493184a2065a0e7c30b14820c220e5c1cb039e27c2497c0990d9524b605b80b9052124ae1f989f092530fe445c492182f6372a48fc2bd0e1524460b6879092130a9414a440388fe177c08b83f308061082479c98d11e52416520838c920718443078292820b041450d8106811f13ac26e84d50a7a278404782a1120a23b44ee86110c1e240c484490f8dea242e4d7898692130a8414989090fc21532484c7ad120f0afc38549038c220a8430782930c12276c15387931205241629e89e1120a1bd44ef490593c2277c3b78691083d240e1c88a130715210e3d6884291e70fdc046838c8adb01542b647cd923629dc48a4791890e1bfa3afc75f13c11e06195832f094a0afc4894757920e29d448647238dea26b44c346ff807a06522dec2d30b79184e04d852286831eb42a6408f890e0d0429e85270a62135427384ed011d00e630486130dfe00e2356c05513b90dde0a0825903fd066646888b481df0fdc3f840d98f9a1e4201cc9db00720fdc077408f82da0ddc04781410275027e0e581cf03a5023e4f0808f0d5a1d44391408f813e023c10081ff014a036412e84c503a61c8c0e7803b03311ab64f086ed0f021d5c356472393c21a1c36689570f661f8c3f0855e86ef278430489db11e6023c1bb86ed04b207fa1bbc9e10c12276c0478903011e027c4f0860913b61c8c1bb8a0504ae06640e980a3039e1312391c7230f01240e12c81fe91e705b40a0813a8f03027c04780470336028c26247678ede277a334c66913c11c8e4f0866913bd117e13887028683117c1a0437793c21e043b789de868314f426a84e709da1d9c29d853d13c20d041bb872302da11d21bbc9e105420ddc046843113b51d9e04689db11e613123afc76f0ecd1ca64d5898688eb097423a46ff8c121ca44ed46698ede1e0223ac141008d0dde37f897b011a276c3048668868314f426a84e709da0d04481847506ee0de429e84d509ce13b4482803b0a7a2784182805d12121d7c3918196921310c437a89de920b23cc2624903811a276a1a0c37706f20c3c1a0810f052a23cc04689da91e7278430488f30dea277a47dc13f028e04ea479c9e102da04f409d80a50d5a1d4c3af820491e30e341c8808505460a42477c10900ce0412476c6110a4102fe05f89dc91d726b4361410b93ba044c04b810a81d303a403680ea91d3304c60a81c903a20a522fcc35505461edc2fc48e7832a029c0cb48db93ce26b42fb48d791a222da469c1ff0152080a08cc2a5061d045e08b811913e1233e09f8149027523361aa82bb0f551e7e01a816f03291d864f389ad12f919be4f3866f085e18742e1466f93ce141c27d870903c2119a30ec4670f3d11661c38a4f071110ce283838887b30fe40c483d9117910c64f086090d5900fe22c8c0113b600fc5b6861d0b0e1c3421944118cde10446dc8d3d1a9634dc21846218cde188239fc4110ec1115633784548af310442bc471f88b21c7a1edc81707b510de40b84368887205c221439f902e1cfa1a3c459073d0c9622c834682e70c9422c8172868b11641a2443f88b20c9421f48c9864a116430e45af864a11642d78c80918b1164192843288371164192841a83c7116419281e28e5b002c396472780161c9a3bfc66f0efd0b0e33782c288af19bc22b46258cde18923b8cdb90ee11d8e6dc8762888f104422344538822364c22948c39b7236f20bdcdb91b7d011e0ca8047033505de0bb817b052122a64f082411446143a0c0c18103060a42452c6970c6d22864a0894513e5227e14b87bd0f46245a3c2c6f10de61dbc331878505261f2c0f583de907309440b8819481db03bc50280ec906f20dc41c8292879f) (ReplayFast.packedGroup 6 0xe741c642d786fa2a9416b83e9157a00ec33984fc8b770d54148431d916622fc1a982d707d2232c2dd82a3052200d442d831d039d0ace125848f008e06540cd861f049606244ee82b301361ac404881ff03fa02b455e8355006a208a159c1890496144c15982bb006a208c4bb87710409187e45988bf06a60fe446580350c3e02440ff877d0711187e1a986b101362774203861e8efb0a8c4114771815a0a5230fc5130576092c55e80ad040a00d441141ef909227841258519091e09b44ee809b0c3e27744f0824b0a32123c0a181ef144a263c35b8357139606242928abc8c3f011c0cd861f13c2092c0ee8357069e131c51288b304de099c29581890e1e2af40e381d28c3f263c35b461986ae2af21a7c9e103ba14fc51242f985f2200a145c8d11a0a0a2c42487b513c2092c6158b5503c6297c6198bef18fa123c42b8a7b1ac637bc4a0866b0e2614641db83ad013609b43588c3b0122186430f8c43172a2dac62c8dc3118a31bc490862d190a18c41f083db1a1a10d469b8d49069e26fc3be8e1903ba131c51288d304de14ac56084c48e2721e44d6866311ea160217cc95f126a1a540f889df0aae242c424878d116622fc1fc884913c2092c1a9869713ba0be429f89ad0d850be64f0878f05f2160a292c03b09fa010c02c89fe8a27144c1d641f18bca251c0f84513949e0eba21dcab90d8507c63b889dd0bca257c530878d13c2068c0d388a513be1c4c52b824b03ba289426a84dd09d614ac2738535158e211c4ba852503120774125848f108e00040d185fb158a2af401d8047158213f4483870b00ba28544d3830507160fc40f881cb0876144a563c9db017616da562c8e7119e2b0e01a8290958300ec04f84fc957f276c05d85b6957b131443b83b3012e0a5252bc7a9157523fe331891c8e27277c42386410bca23fc42387128ee317944238abd108e1c4c3c681a3034e22943b885e5091e0a9c52b803505ba0c1c1f44a5793ba2784068853f0002295a55ecabd13be23fc3204abd908e1c4a3b8c9470bc90f863b883e087b71dc41ed441d8ee21072399c7710e650d963b88364957726b45204ab995121af255bc295098a0a941c74ab58a121af2559c1a112152ac6155829c955f257c165893e955b255449e4aab819e0134323497d806e0744498450393c207741268a24858f140c163490b92be25f2031c83d121501860308063075901ae1db806b07592aa61f4835307c922266948888954b0d4c1ad837c9037277402a881a9547279c41e86c2954307941b6809900f5211663989610cda211254fc66113bd117e22f853884c3277c1308a6f10812a7628282c68cd31b843344a9b931a1ca254cc6630d7518560368614952b021c0794a938176277233cc0910c4d19360c781a10cf2193432e881c9523092c4bb4a8f8d2e27841258a2494170cc4505832c951b12a402a832689b309c43b784d8950f276c0898614950b19841464a838dce21e2540c95708b624ea53fc35b0d8529f651b89e68e2305bc01646338c661c423b8cc9304ba32421a2c771068a28d46044345868a308251acc13182a28d46004a7b9a8a350c1ad4a638ede298c4f04a778ede08bc4c5410f855e0edc087832e899f142426786c494eb1a444c5419d808600a40ce44a5894a126448c4a7393c21dbc349841e94e31f444ab8947127d29b64f38467101929ae0ba886894d3276c1fb803d0c890d0e496834294cf07040de89f094cb157c4c345d58baa1ac2531c0d113b9298649e8a7f1269297e5f78623183a307c4288c010bfd24e6164893894b326b4373898f130d295e4f0824b1046160a52ac9b90a2e244a528c35703a60ed2526c1430392066a525ca1d0a4222ca523c2cb0d65290e4f0824d0b8a160a02bc05713b929063318957122528fe04681fe947b278412680c50b05285e1028a17040d28e62628a2e946f20c45114a3198ca084c6334a2f871e285c1c84a2d8fc21f8c2ab4a299292255c2a94a2593c2160c510824094472634320481791a60a52397c72f189e31723e7c53d0b8613ca36ac35b06a61a7210cc6d50432189a3dbc24d0ec70774122464193ce1adc54686bc8b771f3c3db864088a716ec366417b88a605ea21bc4530ec50f861f08436868f0d1c6104771868a308a0bdc17b0ee1111e0bd8dcc8887111c6bb8d8a86d3110c40b83691a2d230e2218d128af3110c68844478af2230a06bcd8f088d035606a80d6943f02fc4ee4a1d817e277250dc0bf13b91e0628f878093b300544ec4a19833e05843f18980942b069c2e382a70a99284e4f381df11d5284620689dc91e714244794869817221a2400c691100125fe4f3898d12fd0bb617082ec868700341a144c9834e1322018c04d00610d862148360884b0b6421288cc81b3211c06c495d92ba2782022c0c30089173e37285cf0bce1ac23f4c7e913c11ec641787b08c471c7c3114a0f8bd614ba503c01d00321312502c2a105212216138888513bd280e3f187e1052528064d586bc93ff27740868a21020d26664ee826b133127f609689f093f71094213829093f3279c2e184f493ef170c14e49f58c121ffe3b786f50ffd27be6c6844693db014c32349eb891a0b1a4f4c24f048e27c24f1c0d113c5279614982cb0cba1b8c32749e3817602fc23289da93b31e6c15b40d781ae0a42327c64f0519)))) (q (q (ReplayFast.packedGroup 6 0x86c417883313ce20d44ef80e11196118c234895705760fec4ee82e70e1a145c4dc846905760b9c231845b08d611b44ab87e30fa2280c43f864705422a7c2c785e105220a0c17c8aa103ca24bc0a2876f0c2e0244159871b04911c363d980dd0db2062428b89b908c6116c235846d08d2255c2c786630ede1dc414183df0e36098c35d880300ae0a5c5268ab30f011b6612589ba8437277c07089e707a6118c23482bb0c12292c3f089c703ba13ec28341fb94f22b22070c9dd0e1a20bc41989e7106a277c231846907f6086c17384690436145c4dc846308b611ac4ab858f081a198c3b8876f0506098c235846308b611a42c78663143e232c23689570ede29c41ef871b01c2015c40282970f020ab42ed845d028607ec159421b93c2288456541fb83f6086c36c470d93ce11a438689e113ba2884565470d88d2118c4ef83d314961a443f187e110fe29dc27d87b4895f300438643d3919220c41e941f583ea12ba1e9c3d31192277c2348ad7057629f256bc98d0e452b560ef86f50b06092c4f048559a36341419e885495a7181c4f248c987a611a44f388c905752b46346865d0c9d2b3e20c84f2957317ac2ea463984d618e2531c30309f923264f3836711911abe12e824b0d5d2326236846908c611ac22d88130b1e1a4453189e707a6255c2f08a710c8e277c331876f0e36262c20c84f313722092386c8c90e19298e231846903be203222bc45705850f4e55c83d306b60d9c3c343d39572298c4c683d31062261a1e9ca63135a277a1e6c3d3052a35cc1e68d74959b07845604a9b90562a6a531cacd094611a423183fb08922ae44ab869113be26e43318a630e362092566c9e101a22772412c8410c2e0a0c41286488e1b161c38680be959727840ee859a959306c40d987a295732ae44f080d113b91e660a082908cfb1e6433e4ac78f261ea42a64ab995721bd44ef4ac58d9e1b5c14b49c984ba1d644bc421798ca085c633459f8b3e0b9c4e482928f471ef448d85810f46196c14b4ac1828204ea55fc36707f52ae60ef846308d22032559c2ad08b90dd64db8374901b279c1ae880c9557117418a806a94f7034c4ee426d8fa21a541364a4f949e0a4a4c2c603130927f618b831908ba0ab4477827113a5191e01a864706320c2a462c4810bc1038607087f08f8b19442b54111860e0c2c08889fc8def097412586cc8a4b1bdc29240bf8dee02fc462441194f61f14208403f817e1bdc01f46dd94f61b723a4ca7b0e9115ee53d857a82e702fc0b9443f817e1bdc21f48c9817e23222d7c0bf0dee16ba0f1c0bf03c5161e37b85868e5b1bdc396400b8dee002c61b8c4c8ac31f142b0456b8f8a15aa552ca7b1a912a5e37b8c3494af1bdc61947c994f6352a355c0410d5606522bbc691128e1f242bb4a4f8cc2244a32cc659124a0b5a525c8cb0c1222d250ac035005926864db8a40932f00d455548878c121d2a161c7c50586221a4bcc143132202b410244598a12023422c496198e230ec316402980520cca486c9490d0e24da37fc48f12921bfa45fc9e710621e1a452c0bb13b922763ed88b6911318bc1f04857891e24da3eeca490609016e03b805b12f1052620583e2827b052409e813a8fa7268468d47c593be38b44dc8e2e8e4f1bdc61a87268efb317c4b04217842e084c14a47718a2e26e452046f7985230ac0efc1df13c21bdc4ef474780ae168c4ac471380760cec0e746b792423762358c1b303621ef2342c6910d0919f6491890c8ce705d43e2466b8c620f6a30fc1891171176630388d10fa622da248c2d3111627c424883308b2b181c3ee867c8a5f13141ab83928a4b02fc474811f118914664ed808907ee03b220dc40d00aa0e721eec29312e215321cec4a305a60c9a07ac0bf01ea2e0c5c9841a86a3280c49a431d863a02fe5aa8b57017e27721a5c5791a4d083622e820d11150c765c181e285f31a6414642d7922e2a5c48c42bb93c2092c4f081dd06a1048e091834b08410ace2ec84af132e010412e81948517026c29789de84db168c303859483e30f0404b870e83df0f846378c84820f07c4559895f0bca1e3453089351216278434b86951092277c2ab81070e26092c4ef85571092146418e89db143a07bc04d89dd01a2033452581890a260aec06987b51092146428982bb13ba0a6c247852510460504159898f0d6e0d5c3cd88cf157907be50e831d13b609b428c81ef143a1ac404882f9051605043da82d70546175422c41ef8f6a0aca083c1f112161e344f081ef0c06277455f40438076065c02c8043020d0c7605d89dc85f328741fc83dd06f90b5e06989dc851729a44ee41ef8b6e257c49a869503e2277c2ab890b10920a6c34b8a610f1a27842f2848f05f22aec28c87b503de0acc0a18141128e0c740c489dd05ae358c2f2878d12be29840f8890b126a1a5c4ef86950aae0be455d83c313c2212428c87b503de0acc4a38d0518fa313c5f78325068a30ac61a8c3b188e3174247829b0286050418e88df128a2504472866b18e6322420e857916aa2e0c0f18a5f1866310c62c8c6f190a0f8468688890e4e1cbc1b2839f1a521d0453d8d4b0e8e1d340c48dc3113a232c6c28d530e7e356c6b58d7d13de0a2c1ab89ad0d850a2e46583f91706277442487b50a3227842478abd0076149427e809b00ba1ac469780910516) (q (ReplayFast.packedGroup 6 0x1c9c54b831d14be295c624872f18fa0d941cf87db1a360cf43a28c010bfe0b7c6c28dd31bde2be470d80030322304c2c38c450efa322420e85791a4e34ec3e48749076e2a9442a83e10c1a3212001caed06ae255c034848f12761a5c57c8e1b13b61f8416586030b62370c6828bef064a0d143938a97063a297c52b8c490e5e31f41b2839f0fb6346c19e87450fca30042ff8aed05be36146e98def0006007401088e90b0e31143be8c89083a15e46938d3b0f921d241db8aa510aa0f846428c4f1605000e33189db142227841258003142227841258771057e02540ce833b065d000e0c28003033a0cec187832f057e245c3de85cf04491836627860d18b225821dbcd631aba2bd2112c50706fe07fa0c2ca110449025626286e480d3277c3f28a1115da025403489ad145a26344c3406995da0d5c70d8d0517de0c941a28727152e0c7452f8a5718921cbc63e8365073e1f6c68d833d0e8a313c62e8845191210742bc8d271a761f243a48c010bfe0b7c6c28dd31ac637bc2d883b70b62386c0c28d0517de0c941a28727152e0c7452f8a5718921cbc63e8365073e1f6c68d833d0e8a313c62e8845191210742bc8d271a761f243a48a110fc21f9460085ff15da0b7c6c28dd31ac637bc0348b03190a0f8442a8aa51aba35ac3ad878313de05ec3ba877f0ac210f420b856b0ca218946f38dd91b862482034c9e104962644098895702a612cc25c814f189e286418e8bef180217fc52f8a57029a27841258195006a2bdc03484db09960a7409d8291053602144f281fe876f0edc5818c8507c221545528d5d1ad61d6c3c189ef02f61dd43bf8561087a105c2b586510c4a379c6ec8dc312410ede3f28af7142213141db83b3055e0a5404b89dc95f326b45168ac3931a261a04ac14102862bdc4ab8357098a1b941db83b3056a0abc18a82950616025456146e58cc61dc44dc82bf12320ed44938b05012e2772112c507098a0edc1d982af01360a542ea86e512ed06163f287db15ee34145f78325068a1c9c54b831d14be295c624872f18fa0d941cf8d1b067a1d1450889e1180217fc57682df1b0a374c6b18def02de05ac2408af91c36277c6278c5d108a322420e85791a4e34ec3e48749030a277c6278af913c22bb43ed8a110fc21f9450c831d17de30042ff82df1b0a297c52b8231044a2bf40c5814306160c64477845c95fb27840b7816b09022bdc1258afd09b6132c14e89830536279404281fe95fb34145f78325068a1c9c54b8c490e5e31f41b2839f1a360cf43a28c5d108a322420e85791a4e34ec3e4874913c205bc0b5848115fa13141db83b3056a0abc57f8982830b01a40c581850616304c6e183350b0e16c42088217188a348c62c81ef1a19082664283e080d334145f78325068a1c9c54b8c490e5e31f41b2839f1a360cf43a28c5d108a322420e85791a4e34ec3e487490cc6386c4f0824b1ba6358c4ab8def04121dc44dc82bf123216c44938dc30822348c68683e1190a2c0c034420989f2141a034c507098a0ed4582808b00d20822582c29508ba0b32581c01d004228c44748c6f1603161c6228c5895ff025414a407f80fe1b2a57ece1b18fa374c6b18def003a008451888e90b0e311462c8c6f190a0f8442a8aa51aba35ac3ad878313de05ec2d887750efe158421e84170ad619443128de71bb2370c4904afb856a0eb257cc9df135a28b44c689869557062c0a18aab06152bde01d833b06152bd66b5875b0f061cfc4f78775124237646f386250585250e4a18a1f04862772579c9e7135a28b42f64aed94fa277a4bfc48f127504a609489f085bf2bb416f897f0a7e276c30489570d2224d43f089c713bd2bc614e829095db2bb44f04aef8fb6041a576c2df0a7e29f44ef42df85be29f44ef497f93ce255c3488a19126a1f842af897e853b0ad414e43c7878e02541da41338a2204cc1db4aeb8a22140427c4ae980d6117254eca7913662b9a541c25b15390b7e16f89db0c12255c34889350fc22a0c4e389de9507277454142df85be0d3c4ee430f861e28241864ae7928a22842b489a512312b8e288806a85bf0b7c4ee49d784c6275a16fc69712ae2b8c49a89df0fc20b7c4ed8609138e10140688aa895c72784541481593662052541c0d1080a0b4455446398496077431c485f93c2034442f434f93c2092c1a7464f9ab2359c1e18d7884af095c0cb42ed8cc2193a11cc04d01720bb2077c23915c603ba462c8c50521264e4c98a8295cb02641484ae38d2229c2570c76f13bd03be23580e113b603ba56fca8708b92b76542890295b700cc0164ad9931a1c8a1f2c36707de03141f24ad791c21f6c45e4acb84be0ff454e4ab393be1dbc34886f5156508e64f0823903ba11a423689e101c2276c1288a2513b92b2633386dc957302ec4ee4ab393be15642f489b713a6290254fc6e30dca0a4a53bc3ef060d041608289dc8ee71f4449f423993be28dc4f340b1847202c42c140098ee600223d0c1dd1426277a3c5c7a10f1523261b383ef0f8521e60ee86cc8f6b1be43b5c65d05191d2e3b5888684330fe410c426584ca091c120470d8de62ae21e9c76f0e950ace4f086870d9909261508a028437280c43685d481c311a41e980e1131a277c53e821b143e182415d421b9062250c516887881c311a44f380e10436182415d421b87a6) (ReplayFast.packedGroup 6 0x43e4ab810f0d2e24d43f2800312ae043c34b893b091e00f418383f682a70c2c18a83170392073422e811102a601aa0a7c88b029d043e00180a30a062772051c95701461f4444040a38006028c1d889dc8167062418b88b907f20c3a051c003007a278429f852b027209644ab80a30fb62ae43f9893d126a123c4a28697032e239c2638131016612cc25a81d7064604c4183830b02220fe402e82c5117a075436985968147000c01e89e112ae043c1b6836b13060a74087800306da27841b5898309ca077412c80a3028208c44ee43b78c0624e214ec7e509d224f42478788846321a4240410f800600f44ab810f0d2e24d449d87e5091e0c1c1fb414f92560c3a0a6cd731aea0f341e883c90395043e001803d13c209644ab867513be000c118803d13c2077412c8957021e278429f8d8518fa37bc26884e71c3605345c181e2821f0a740518143021e13dc283410f95f22aec49e82bf091e0c1c18583d915d1028e4f0813912ae1bfc4c8893d131204c450184b3053612e40a780a30276171414884c710d2043a0a6cc4f13be0cf468d8c011a0a2fbc1928345152e1c9c52f85ff14ae31243978c5d06ca21141cf8c890e8a10742bc8d271a761f243a483b7154a21541f08c8516060532118c9e1143200f40ee825912ae136c26589df0cee1a5c118893512761f943f0848f053a2bdc1858983066a0a6c03e808113ca205a33bc03d13c209644ab86750996136c4f081dd04b20a7433b8143029919de09c89570dfe264449e89890262280c259829b0972053c4ee88690522028c09d46758fca0b3c49e848f032e1e242e284e9098e2a8408742cd866a0b320a6c08d07ee226c29740a38146053232dc0990759194e64283e11a19194637a898a8c9f196c49286530e2e19da100c201144e080a318c14105bd18be2c38c448c1b161c316456b833a31bc2c383cf11d10ede6e98dc30b620eda22ac4550cea15aa2e7c9e10a7e279c4d685b4897f26fc6868d791a46359c257cd37154a355a08ec11d0262066a21fc71b13ad043e0aa8957021d0b7e1258165132106de24689f081eb0abc19a832e800706dc57689db05be03d452588cb0c1222e40c486a7000612bc12589dd0fca05940ee826b048a033421f8481028206ac4c8443f83ba05944ee826b048a28340d5899102860504069829d01ee0cbc22e8097087e2662257c7e113b618244e389de887f01dc1da41b793be276c16f80f514961a9c57680031196182445c87e1036e271a142c005129506de3f187e110fe28340c48957046e08ac0b287e510b6092c3f0860913ba206c477809b013217541738a0312760a8424782910b9a1174197848101ee0a7207ac00315da0b7c4ed88cb13c2092c07a87d104f503d657689e103ba000c0b2824b036e000c4f0824b15da0b7c4ed88cb04f60d5c4ed82df15da000c4f0824b050a277c6e98def0b622be470d831d14be295c4ef8bef064a0d1454b8c49189e31744228c7d1912107468285790e4e1cbc399836910a236144ed88cb1a36284419e87451a4e34ec3e4874901ea161c622860d190a0f8442a8aa51b860eda0dbc1b704810b0e0a1845c84f709ec45a428591960df413dc9dd143e169207ac9e102ca092c5b58bef13ba16940d58a1f01ea264445a81410fca034c14e80f709b60eb213acc13182a23a41568ac4844b358c62e8845191210742bc8c5918de1d0c6938c851a760f843e48d0d0e92348c208419d988a1832087c131016612cc13a827b097d000e57689db12ae064400187d11101000e4ed82df15da000c3538a4b0fca255c348893b091e2bdc4658609117236144ef87e10fca0d5c4ed8a1910fe1a443b788870ea630ec3a78ad916d60cf468d8d0517de0c941a28727152e0c7452f8a5718921cbc621877d0e660e7c3a286910cc61dbc35980571c361c6c50c887f0b6224ec0c48dd31bde313c62c882513722a740878285042e2e0c5ca8c6f095e322c316841d0c5e15e41f08d2710aa34ec55287c90e92370c1db419183be07744ef809593c201a63b78a7480070b7c4ed88cb000627744f08957126a1a5c576824b116a287c62789df0c0626043c58583127a2e0c4ba8189180236142d887b1134e01a46828bef064a0d143938a9716d60c7452f8a5718921cbc63e8365073e346c19e874518ba2114644841d0af2349c69d87c90e92278412585ff13b6374c6b18def056200740108a31160617f44748c85087e0f84318885507b62a943338d5d0dba35ac327875b0f0626fc4f7844702f637643bc8de70c4a0b0c70d8993030901a61ab8d0517de0c941a28727152e2dac18e8a5f14ae31243978c7d06ca0e7c68d833d0e8a278412584c713be313c62e8845191210742bc8d271a761f243a482bf0002099c0aa89db12ae37bc0c881411b8602542d889df0cc6374c26e89b91c3624641db8925154a17f442a84af00d102561d68099020202520c8cd0517de0c941a28727152e2dac18e8a5f14ae31243978c7d06ca0e7c68d833d0e8a277c6278c5d108a322420e85791a4e34ec3e487490b62123c4f0824b13b6374c4ab8def1322011c09884b3096a075c0ea86cf0bfa12bc622860d190a0f8442a8aa50322137426288428323386c6e183b6830b13544bc409589d2216c148406987c231143068c848007277c03485b11b8634145f78325068a))) (q (ReplayFast.packedGroup 6 0x2c121bfc507136e29040ee824b12ae031c185837f0cb2234c4fe431b8636279c4ee800313be172a2eec48f1501172e33189b713c202ec12889570bba00f41fb85ca8bbb131c44288751225172e34b80c7091e2a022d6c9a311410c6e4f389dd0636278406884070a7e2aa4168431b80060c6c4ed4599936e1eb4520431b9196277c4db89851482139443787ad15a622ea06bc31b01ad165e52f8a568b0b34e4552458393b600f42ee80eb04a21b022bec76f13150f4e34883d28a9711741884547857a2ba22a1c271098d14a65ca8125172514963e8888089a70af428b84d309cf10340d644e58fc61f844f244db807a0ff424680c6876f06841db44d393c202ec01e871103ae079c44944cb819a285225dc8c111be22f2094c26b0489049e09381288973277c348876f0cc6209225bc947127512d64f0895d098e030c20c41b58f8217ba0d9c035061506c60da81b10366227a259c7db1269095e0de8256888f111c6ec42ed8dc60bb214ecb6b17de0a742c380050a490fce6828d1b067a2b220fac1f50c4d0fb64f085c509a50f86691813087b3251c3e8893c87a3279c28b8abe879b0ac414a43c985961a0a001c95700061f4444043c7991210720a6c14d0f720f321d6c1dd14490356445832e8007000c06a8957075a279c3f087e30abe1e1a1d6c691126904ce37087530da1000e001813309510c8e29483ed150504ce099895700060c8c06a8691126a28444ef83c7057a1f8428b89c71206277415081ad075a00440eb43c7878e0af43f2851702de05ac24087a7075a277a1e3c2bd0a2e10a44ef83ad8fc61f843f2869112ae1dbc43f83ad130606b44ee43ad938e0c5c3608a1d1206276c12e89dd0cba00f43218a870d760be422e81450392064a099c0d50646255c0018691126a04ca18bc76f078d04ce4ef82bd0fc61f843f286910a2e1dbc43f81330fc21f8c43f876f0fb60af43f286910a2e255c125831713b618245088357075a01ac04d85d50526197435986bb00ae29342d64133883e287448189dd021e0a8420681ad02650f1e43f898a86db1f8445889c68647123c06a89570d2224ea083c7db020d035606a822713bd0c5660e8a56818f031c18340d5800603544f081dd062a05bc0b5848103ae020449989dc863307242cc431783ba00f43c483170902075c040893313b90c5e061810e862b000c06a844113c2077418a89dd01762a840eb844d15810c5606a89e1007a030c38889dc8627212c4a542c5859624ea15bc48f12750a765b589db17de161c05f88210bf908c64118ac0844f288c4f341d789d204ca0eac50109fd06b61b6865a82c7141c2be40d581aa277c51b89e682a7161460a40d58006112450882bd13c2255c06a869702de05ac49a84810fca0eb4099809913b903564f081dd00061134220824b1582054c1b3853f05a20adc06a415382a6276c00182bd142211244f081dd089a110456088cb035a054c00189e103ba11342208ac10892058c08780cd13b9035606a8582835b28644ab8935116a1a344ee8a1d0c06043c149848100022b941d641638fca284415e848102660eb404c89dc82a727840ee8003089a11045608957091e282449e89890fca280c14d813313c20774125815313c2092c0b189e1044e1c444ee4163898e03344ee4153944a2772099c48113b20a42098cd371549028e01e89308007000c051412d93ce26b42ab85ec818f0c4c18240a394fa277a018c5e70b95001e0f081e50521000e00180a312ae1f4434889348007255c0188697025a00c434b80c7000600f4051825912ae24d449d848f15960c2c18b8131095a06b4515816302ce064c240814315561174288820d000e222a098c03d091e0c2c18b869704b2255c0a9803d091e1a5c12c816f026600940b7803d091e0c2c3f187e10d2e09644ab813113bd04ce0c981450266277a0a9c1d5007a123c1858317062a255c0a941d58326050c0a0845d09020ab455589df0ede198c40f89b913ad054e3f187e10d2e277c3b78663103e21fc35d8825039226e422e806b06da0dac24089830542240c4e341338fc61f8443f8add138d04c63b7866310fe262c35d81c915be2772018c0c7000600f40518957026212b424b80310fca0c4c16a893d091e1e2427e8acb060a120427481bd07e607944ef89f115b22baa018c0030146031c09884ad12ae00c40eb848f0d2224ea018c0a30006031c098803113b904c64ab8691025a1a4401e825912ae24ec24788e709fa2b2c185845d062a04c443489dc82631e2418b848100d614444ef81530ede2a62096c7e51269031e001803d0146255c09c80c70d2e08d449a893b0fca123c53b830706160ff409685430a9612ec0d784b2818f04e4001803d014609644ab80c7092e04c411887e5063e0c4c190893d091e17343c484fd0f760c1424084e9037a0ff41f989f1078e075409983cb160908c600181390146031c09881d7091e028c4ab86911275075e01e878909fa0c1c185848107fa0fcc18a8335062e07563ca8ae314cd04c616a80030146031c01889dc821f0b5432340c7827200f412c89570d22226449a848f0fca1e2447384fd14ee0c1c185813107fa0c5418c845d062e12cc25b85470a86077411b8045090201ac03e84db15e1028e0518003021e255c0638697128e24ea063c7d1118e27840ee80c709a5) (q (ReplayFast.packedGroup 6 0x7ec0d842259a360cf4112456593c21bb43a984308ac700d42e14419816e08e42e143fd91d20c521f7c1dd049604a6069812887b70d5c2b242c385a21022092c4cb06c21062002c66b0e4a0f3c1618b95172617f40928005042d0f660f185fe862734ec315419d833a15ac6378587000a0c4a15bc50507fa27aa063c95707b2031c4ef41118a0e023410140c792ae04443488935018e0adc4ee83db018e02ec2db42b78b9e28742db41178a02045a063c11107b600f44ab8003018e158c1f782b6818f17541ed83ef022200f406a80c7091e1a442f942b7818e1a4415b45d58222035400180b3149618242ea89df13ba132c0c88a4b0c0218522eac5cf13bd0f6e1ed89570ba90f6e1ed81110006263448789de8bab1f444404563931a255c52588cb0c121f8c3f0856314ca157c47188dd133e21c42ea8691058a22843a7874a87b70f6c22080d487b70f6c06a80b307a1150e0b2826287b7000c4ed80d50166150c1ed84410c0918562158a5b09961e6c30e4605919622d44ee86050b9e277a302c4cb0322277c300c36d14060a84536454393b6182408840b388d202ca28fc869016e2312226c46901650c6e4db87af122508ae3198af4821f35b46be40b38166043c4ab87d10d2224d2106cc3b189e0c6a059c10f0d22277c4ab8935021e02cc11b8a1b0b9d02ce05985b683d707ac43f40b3821e1a44059420b841a082c44540b392ae24d4059810f143608dc2e789de8167277c08780b30a7e08aa1b6c6010e1908ae4ab869106da24d2059c10f0d4e000c06a8a4b0fca182405989df09521a4452587e10fc61f9430489570ede1c3443f85cf14061abc11a822b0cba1acc35d805711de147c22e814303922642161cbef0cd60c6c095815382a6304a087c11112ae1f444404063945a018a040c10f0f36276c30a80810586190a1d6c0d313b904461ed803d0222177406383f68223278400180d50882150c0ee8697075a094422689dd0c0a04445124605875a27744f080bb0b6d167e30281610b3d0d0e009801506850ede0b083b68c9b069c37c864c8c8f0044007896686d31ccc1b4436586ca0da21cfc733073d15861b2839e887b158421e46398f921d22319c7c91ab918ae3e48d5a868f0d1c54b4345868a2a5a20ecc8b0839181e60f8a56890726e44ef44038906100a18bc31713c117c63e789e686ff1a6c1bf4133826627822f7c777102917ae57589e682c7058c4f345db891e1aaa195c8e103121ab419545cf8fc2271a2e5c01113b116d651b89e68b5f09743b24323891a0c8a2c6c6e315a102e605c8ada8aff235431940b7816e2a822b4c48f150112e633489e088931bc4330857e872b015c1ca4397857e0e5a1edc3ad0006150c1ed89e113ba132c06a84410006150c4f089dd04960774512816b12ae24d422489df15f212e21d6c0030a860f6c34b80030a8627844ee824b0759150e4f389ab0be1132e0b784ca87b7000c4ed80d5089a11044ef811107b512e6283846709ed043e0b7810e87b7255c49a89e101aa11242208af906ae13dc283411193c214fc46586970d1a1a5408883db0c06229c4ea829287b7232c29f89dd099622d4501829b159a0a441b0437f8b460dd63b7844a85bb277c37985eb0ede1562040c1e5010207fa0b3c25d04a21b3206ac0d50006279c4d585b481270b740b3407f812601fa1a4c8d90d910c6e2d783da8553050c0c9416782ce265a13cc75d0e9e15a210dc7db1269035610d803d04f206ac0d780d50d22255c27e848f1275086e06a869112ae24d44ed80d50c120aa410d43018602298a154c279035e1f844ef89c70c722772146c9b10011086e4ab800304f2276c0d581af01aa1a4449d88cb0c12177445c84fd0082277c4ed86090fc61f844db887f04350a1e63788888437276c46587e30fc21a4410d82870b1a0a4c32f88f905190a1e47188dd0eba1d3c2b4421b85ae246c32f821a84f3035400189570d22277c3b7881f136e12e43c2893481ab277c06a89e102ca09e42e7885f13b909ee22e829505520cba13cc0d513be09e413d89db14fa0ec44ee427b93c2092c0b28287119627841258af904f50a1e5798a13128509f647089a884f3277c00189b71482000c4ee89e701aa278443789e304961692131c9e104960774120423f8cbe1bba0c5c5870c5505564c1823a822322e44e58603140503564ab852501aa286400189df153616642ab40d593c2000c4f381dd02220d9c29f8aeb13ba278429f81dd12ae101c068834f047e277c34b827102aa099c4db866312760f7c5208375091e015c15f832305a20352088c9e7031627744f080bb154200f40ee895709b61c4408889e703160c6c4ee89e10176277c00185b7136e29044378599007a272c23287e50c060b2c2ee837e8223224c11f8801090213a40aa826712762bac2478110831727844f381dd0496000c4ab89db1196277413189df13c2279c00189db13ba232c18d89b70b32290443788b91396278c30187e514060b2c4c485dd136e290443189570cc60b5c4f081dd0496141c1bf88f50cb223dc42e80910bb607fc4e9818b0a85098e51286971276277c4ee89e1049607745128697136e198c2cc837514820b5c15f886f10ea0a1c45c8a1d0c06181c11f82710692291c40f86bb04c609e402b89d7072a0ab42d4827d0db61ff449381c9098a) (ReplayFast.packedGroup 6 0x59c4ab8081000607ac2478833133a24ea0f5c1d702ce123c4ab893c82cf059c0f588ad12ae02040eb81eb105e20cc44141af835e06ac3b786910d5e066a0b3c04510a22fbc18e8623062a277c6278325068a312462e884500161cbc0f5883503ae37bc4ab80811b0a20c4413882f1066386c17384a9141a374c115893502ce16c425b87e50fc6280c61d893b1a0a2bdc43f8661150a310c1cf814511f2370c48c891713720afc4ee840d01ea01ac10b8795044a0b7c63d422b905e20cc17384b283f31c044ef41eb818e07320ebc045094507364f38831033b089c4ef40d593ce1bd44d686c481030114254804510a22fbc06a831d0c460c544ef8c4f064a0d146248c5d108a002c3978c7d078e0da46e9808113c205940ce853d0a7e11346f78d851062209c41985dd1c36358c3dd89350d0616c40b387e50fb6341461d8d1b0af2310c506833d1a4e31643a18d3b0c72370c11583e11a1a082463789dd042e103407a419d93c203540ee824b008a059451289dc82cf0bb4501893481df34ec31c40d593ce20c407780d4823b192c6824081810220bc41982ca81c306ec4c840818dae277a022c9df0dca25a402280e108d202043b7869107be059c49a408181c21b9402281f901023004413882f10620b2c08e4167850207aa08ec9e113ce14fc6c28e1b1ac631f42348def03f225a46e98bef064a302462789df068a002c25b85b107fa24d46828c3b0fb6311c68d8c5d0e5e0cf414285610e8a0f1c2bc8d271a7618e46e1822b07c23434104819d063a17fa070c6e5008a07e4040896913be038408e86f10d2204e65018934823b277c3728081008a03840fc8969105e0b2c08e8a03126904d64dc8a5505060e5a08ec6e5010201140fc89df01c220c44138d63105e0b2c371811d12d21f6c49a411d9a362fbc1928c011812313c1a28c3b188e3174142800b0e5e31f41e3836912d2386c6f78dd3096e16c437b8d051b0a0cf42bc87451a4e34ec31c8dc30822348c6868209033a0c742ff40e192d20384231846b08da276c08e86f50d22279c41a83fb13721e144ee8259127e147c0a086fe823b077c4f085d101762772022c9df008a1dbc0b386e5106620bc3e5808112d220c44f389351156107c11d86630e3620944d986bb12760a244d283d304ee0a3c4f982c103ba286425581450d5e177434287e515ee23e448b82bf03ae04e42958235149a066c08e81cd13e214041028977026a04dc582423b8dca20cc022882f0f96059c4ef896907f9059e3728833008a20bc3e5896913be0384235846d08b6276c01e823b007a1dbc1ef80570cc61aec1bf86110ebe059c4be89dd11ce103407a8489052a025c4ff423b867e12aa111c2590f21075e4f389df0cc61dbc3e5871b104a26e43004045810225a46e986e517de0c946008c09189e277c1a2800b13c231f40eb8223008a14f429f8def1b0a209c41788331062358c70d893507921f6c6828d1b067a2e0c0f185ff0c0e312462e872f050a15841e387450af2349c69d86391b8616c41fe822b033a194c1f040458dca088c0eb89e1010225a44ef86631062011449d86011372246447c8a19095501164f0804504e22774070849513b501164f081710dca088c41a81d712d2277c1ef805701c2118c23589db008a27742f080bb047512ae3b582c8894f277c331871b01e319240788702892b02ec42c42238dca20c44f341d78dca1a5434682c8829f277c4d686630aba224438d80f1841e088a040c9df0956020407886f10de61a440eb849881e303c437289df01021dbc24c86910956125449a82a1148a209c455841f029e277224ac83303ad0ff6272893483af280c49a41c582560f3c0a940f18dca20c44f34081888203c4372808112f6077c28b8162829f145c26584e703ad03c6372883113cd02064f084ab0dca277c1fe89db04a21c3441a8711104e20bc4198831059612645228495094e136c0a78a3b01e210ac21484d1126a15a42e287e509ca0202078c9df13c2145c07884f6829f0ff438686e513b6209c26989dc81e3145c16589db007a094449a87e51406172c16282a10ed61714280848f028a03c40a786430326071422e471189561b94417883309320b2c4a3893a8e1b1b9441889e68def22b44178833059624d20d9c2d503650ff61fe86e5104e145c41789e110660b2c07084ab13be24d450182c505421dac522824b091e05143cf81d709ce2772142c845050a212c18a43fd8dca20c44f3419d9876313c4ef860710220672142cc73050a0ff2377c03d02d61e221f0cd1b067a0f82363c6f50d8d1b9636b89de8dbb1dbc34886b48daf031c53e422392320a0c11182968d9f208c52146c993c2092c4118a24887b27745c1800487fb31cc42283cf07f9105e21e84168d6b1d4c443410d812e0432356c6d70d691aae1ab880e8cef230c6934675806e13f2334c42f0b861204497465b8b862312063c0c701dd18b63e5881c8c3b21a405b8290822f141408b461594de15c20b6c16d158118164c68722800b313c4ef8c3b18022fbc5b5831d0bfe00144ed42bb8dee07fa14ec9df09060aec52a4005853a18b400242bb857e192404d83b484c727840b882bb1442098a300c1dd07b517ce3e582930b4617563b783de8b0f239c14a43418f260d022b5ca1d150e277218dc663050507ee331831a8363))))) (q (q (q (ReplayFast.packedGroup 6 0x26dc33182610e360a5c3de87a512391b8e16988128dbb193414946d7811a0ea2366c51706ae21da250c493094227c2363c9ad13bd1abe20682bd15191a161f489288d07255449a46759356178454486c28ce7278412688230a1d194e1a9886a8ca3287439e850e8c9726bc4158ac281db22cc4ba88bd143a0fe407646438a12261a316c691065918a633f832c8c4f120c28b89128c3f092c3b143d193ce108c29d83d081db276c24480ed0529185637a83d289db00d447343fd831e13b21a3c34718260d141928bef146630521c1c04107050e963a983fc843f063c1d2421d843e08721f7c16507dd05de00881768b3f1d4c4e44289851227821f2c53f07c90cde0cf859e856f05c419b41d785a6075a0b3c48702cd097e12f82b68c0318044f343db87b6279a2b5c6090ad5184637086dc851b258c146457393ce15cc279446b8fca11aa047c68b011d0dae4ef86150e050d261b58348825306240944605936a2782174c2e914d50db6416836c835f06bc2cb45e381160bb22f0ca0113cd177600d801911d1172e010801d11d1170601e87888b6700f43cb43bd854a0ef451745ad93ce26b430545938f7a0a5c3d287cc8afb074c51742818502279a2bdc9571275159622e8331865e2834198455d8fca075a2a6c29f156114be21689e70abe09a228fc5ad123513be4f38007101913b632f83a511fa246222bcde51c32115a1fec75913920ff21c4c2a3071113ae32889e089b71bd44ef44d5943a18242db4397895201541cb8a8c89a7121c05144d193ce12ae41e8896893727dc148449593ce26b4363446b857e1fe4193420188ba038c045820088b7142428386c4889b06242e08a0d065d10660c48407116d0fb64a385e4879310b421784ef07d90ea60ee850711a50e464f386e7135a130a05cc9651225023e37e849a80d3023c29e89e113be1bd4034408f93ba0ea44ed80b907921354276808f010e0dda05cc0b9016e19ca05cc9db13ba0ea41c889db13ba02e21c8c0b7052101be045806f04010aee1fc84c505da0e440458908843b051410e82ba882319d414a440384b228fa1fec7bb052903b604480ec87930ff429e89e10dda0f221fec3fd075213ac26e84ed13ba10341a182a7011e0676352819c87fb14f42b289da87c3148452c410d93ba044c086434381320d0a1e4c98f107a1ca21d4c2a3002e004400a8a5d11890e9632f862c87470a94297439d835606a4193439794920ca21c5c9e70a2e1e6c27b4349885a178219bc697065b255c49d42fd852213a40bb42fb8dc61daa0bbc17713d90bb6482838a80df01e4482806e8583310c4ef8c5f10890ace3e888d6854f007400c8097098a0eca0fdc96503f501be03c806f07150a263e5857c850b279c37a88ea85031bd4361426993ce20f42f1422793ce26ac551422593b6023412c8a688423121c43d417f83be07743f440df85a6037a094c2bf10060c9a06fc0df13be279c418822681bf277c06f89db025214f430487590d0e26d209cc33502fd04a64ef80df13b618243ac821703ae10bc21689dd081a0154343823b08e626d42b680d3066e206c09c840d09461a1c11d8211136a15b42f5826b02520ce40a489e8842f20c430242158af61d32108c1df10f1037e06f89de82730e941d1839c81bf2774022821101be277420c80b70472231415089030f621e4c20d82bf027108462e789570f65038e19a833b01c5082e13983e2833b29ac14840e381c6082a0bfc2af0661041650187b281bf277c08280df044d041606f883113cd02ae05581fc810305fc04040e3842a084414a40df85a6038c29e80df0eb21824343855b0d9a2a2c4ef40df81c608ec06f40e3847604140ce89dd044a276c251805506ce038c153895905fe0a044ef419d820a0d9c4ee822513b618243ac88350d0e292c0ce86cd042e277a112c055094608e420c848102f208ec112847c820b0b4c08282690eb2182429e86870ab61b3454589de84d3041411d80df93b6277c4ee80b70472297429e8055054e128c20d8959057e037c17d82ff08920a44343817903c204e44dd8645010e23ec22e41398c22183c48182c914061532082c2d304762774082813904d2128c02a80e5054e256417f828113bd0a0e403880301650a0620c842f089218243ac847305061d644a483490c12232c41982c91406164c3d986290c4e254c2d982808507292c501829b0de60a444a782b2850321343ab426993ba0394217805509461a0417d823b12b104e64ee810513b608e405b85c2820b0b4c082875913ba015425189df0c1204e417e823b12b104e6343847d02fa26d2082c2d313b6277409c83fb00aa128c2888515081a02dc11c828101be0ea41cd8291020a05e4134840308f90a0620d823b8fb6270a11ac05712b1052628a8148845707840f286a4844b0bf44ac42178de21bcc50141eb857e1ebc19641d7890e163a0d7c6230d120c520cec53d008a276c35388cb0c1205f425182d308fa0bf430f856c808b14f405d80448273277c41886048097012c19d8958810305e4148404582fa09ac3db400392ae277c02280810006067441988ab094604e44ce86f1150a15a40a281ae839b31bc20e419d8006255c04080450946265409cc82f10660b9c09c4167891e24f2059c91b14f2245a001c00301660672001c003104e031c0e6400383ae) (ReplayFast.packedGroup 6 0x87406889dc847f263422c421d843a276c05d89dc843b27740ad823f04fe08743f1855f0fca286c1598009057e08cc117840d0c5a184c24785130906133c3898421076a13144ef859f0c2908fe391821d93ba277c50d815b057e0024119822f0dea103430989ad0a26133c214827b0dea00240ad82bf143610343098513099e26b411785d911a21a7436a85210b1621241da82a10d16087c11f80d3043a0de41a484c312ae0ff2214c70108420ed4262859f0c2909ee06480cd13f609ea210c35714fd102e1ab850705d90f4e15187f0875b1e5431843878a0e0b7c28f82ba87071bd4362436d88ba0cca07fc0fd01fe144a0adc23702b6277c4f387710c010dae4ab88fe81671ef4059432b8fa22202190c9490aa90b3626282a505990b7620589f082b7056c33189de82b7255c16e89dd019a0324190832b0d221e6c4fd89df02b623d406a432b9576277a190c91d135a277a18fc8f5127d0b7618f82dd1576277a16ec957046e08bc4f382dd06ad0c7e13d89dc860f1f9416989348517145c4b9427b80120af445289db046e08cc1178a1b01a20334064840d060e1f8c3f087e5119a0a441508a0304f61a44424855f117222543b38513110e186c1454307881a1a4406e88b3116e0d6c1fc81f112d60a444ef8279077a233c30a87ff052a11d4371885685c30b844f342dd93ce13cc4ef86630c4d09ee4f385170ae509e635589e684930ad43d540098012277a07bc03d091e03da0dfc03b037e065a054c0a9015a066a0f9c67513cd046624784871275027649f848f1025002608c822f046e02742f489dd01a22a8c05d89db019203340048233143608841b082910ede0a842f48aa30c220f4c348874f0eba050422d8acd03fe1b8c102866501220b741b5896d0e56280c24f835712ea20f4407400992ae08bc11b809d0bd2002433189188013277406880bb13b608bc11b809d0bd2046450d876f0ab229044ab83d310da219c004874f0fee22e20d9c687110d049e4ab81048233027411b822f0dea279c28384fa81ef1f7418340e58a1a27aa063c87f07a5027604e89e70956277a04ec9dd03e609242b383830232125c256852f018e197c2e6845d0e6e118c4ab80e50d6a141c37486eb085208dc119822f1436088407b83f913d60c3c3f2802706420c7c49e809d0c6208140ff85db0f2a16fc048849d14ce049c0d940f783e6159c1c181190d361a644b8827d0a5e031c32f845d0e761ad4283822f143608844b7874b11720b9c3f2844d01ee034c04e838703fd06ce1ea842082330924231895701ca031c374865f0dd614bc1c185670b9a07cc1198a1b0ad224d43dd87e5052a11745068119036627741b689dd0706159c2e6824908c6255c49a87e50ad214bc063865f096611740e7804104661ad437581f30f760a5408c83f9141a0cac2838429045e286c110818911ba238c226827b057e034c13c809d0cf10db6342883f081a1cca195c6e90f3603344ee424993ba159c195883b107e0b9c07280c70dd2197c29783830b9a286c06685c3043611741d6830f14160fe407b874b0492034a072c0c70cbe1bac0f980e5054a1e543188a7a8657031c374865f0a5e0e0c2b385cd03e608cc50d845d06560eb44ee432b86560a9432c82950a3e18b2195c32b06d90eb63f280cd0b861c8a1b6c685061d031e28386eb0706159c0f98a1b08ca232c41389dd031225bc3a580cd019201543f1879b12ae031c35a822f044203941c287d90759031e063846b13be26dc1b68a4e8dd7252432c862c80cb019403689988dd303244ee465f8d6a141c1178221011625dc039809d05da277406684668cb310b421780d313b914be0f98221046614bc4ee80cd0192170c31642df804200740a1879505bd17363e8870c8acf03444ee452f891e25242e6451f891e25243dd430d866a0c32214c0bb13b90e0e4ed80bb13b90c1e247803d060d0d36046850707110b764a88941127508663ed878c83e708640f9842b0852034c4ee421993ce12ac4ef41f385ba255c34881f30e72089c4ee80cd0192147c2e181a70cbe087c32c893a83e71a4453889570466286c11089dd01760334064851f031e069c150865f069a034c01386bb05ae039429781f30f7a24ec10d8395055a123c4a488f90b52293410f856708ba1cd41c18219061d196647c82d68a3f1a444ab8659140624d42e18ab313cd09e63a782790a3d1ad635a86e90dd61bb450187228a3f147c49d474b916e2a9c45a46ed8d6a1bb44f3842f085a034c4ee46b58d6a276c05d89dc8e931f444a389368d6b1a4435a876f13bd1cf64b8827c8e671f6c501827b14091ca653389908e4f255c32c421b92aa086a267c483099d03e63ed8682804f03e401382908e4b131417647238d221c464ab89348e1b234450d870d154e22da386c7d103310e1e048896d13bd01e603c83868cf319e40ff42e38fc60b8a381c0fd14a11c0624382d30e2515d615f82bd157506ee24381bb09f90c36152830c87730d5c26283b880eb1dbc03a426393c214f413142e18a2e15d20bac17505c2216a37bc703041e19220bbc24b0f2d030e138826b103d00ce061803302ed05763f0893c82b7255c49d414982ba056c33881488a33276c08985188dcb0594051422382d2088a29cc2710ede14e2371c4870dc517a624189af0ae509864ef85590bd2)) (q (ReplayFast.packedGroup 6 0x313c1f1403f97de00fc3f282d30a1900fe5f7831d0e3e0d140058355007e0d540048251007a2fbc21f816509e6135424385b9020a0d5401e8bef001216e426a861513bd04164f3853d0d0e163c2e1829b03d2114c4ef86f112ae041201fc0a918921cbc1cf89df05821df461d8c450dc22fbc3a8876f036600fa286c67f129224da27bc00b18921cba279c35517de25245f7868712ae24ea1f1cc4918ba21121aac31d0e3e0d1463e83e30ac109261aa824889e31bc437983ec89d71224079443f863a10fc63d84cb13b910fe2b0871f068a0f8e62789df00161cc4397866d1876311a1efca03127d075628881d486ef1dbc275434d811a141c139c1e106ed00de201825902860a542448036807300e44ee421f811a0dda01cc039043d083e13985150a660f8a08fc11f0a5219542fe4039807218244ed403989ee083c11c83f706ae02dc046834d000e02041488039081604ec262420f93be1bd4278876f0cc6083c37b83de841f277c331876f0dea13c434886f712ca1dbc37a820f10821c6c358829687bf1dbc20682d30d22255c331843f09e60f7a27bc21713bd13ce02b836e843f1c8c4ab8691127613c430783ed0fc222ac37e821f1202261a278c9ad13bd051e12e81450d5216ca09fc353077904ee09f8147085e04ea26fc2a5090e161a26bcacf13cd083e4b289df0a4622444d686630e36083c420856f1239133e33180b8899b209c56b44b3826216143e98666895b023446944ab8482001a226c9dd089a089224fc957029d11ae206846a891b0fdc1c4444d93be077c0ee89e10ede1a444c54441834605840d089e10d22240c03a40fd93ce141c07e42fd852200d417e442193c21a1c1c543b385b614ec23e4321884614f4190438b93c218244de432183ba0a2a18fc54114790be62ab86c285db15a4389428b86ae0a2a172cd1b067a1d12121c7db1559061e0c3819284830fdc1a6423793ce098c1964115822a00de01b80f280f7208c03d423382ca090a117c113152908a61ad83b5078105de15a8176844324b407941bf876a1c2c04d84830c9105de172832681533004344842080e70b041e3405f89f2297427840438de20be2013c14301520812011c5090a0e0352004c073004605dc34889570012277c33189ad01aa0a1415988a3063d00260118177046e01cc004804305da0d5c0df89570d220b1c1838233045e0884114811908821b1c013858f13be09041c540278642009c49a8a1911461f842af88870c86167c02f838a85db05dc10b89de837f1dbc4ef4177846e002413c405f898a04d417682af066a0ef402f844d05e613a417a814102ed04d626285e3052901de573893e8087276c05d89dc8013277c03980770046255c348876f07be202402189dd0cc6255c348876f07be1c6c4f38009045e08dc06680c90b8624d450c87e1072a16ac28d813507b501de24682df091a010c4f3800913ba033406485c30176276c02a89df00e60624119822f0442255c34882190c2210a418381bf01ea0a5404b89ff00da01dc26684d70765123602189e7091a10b421780d313b912364a4862c88831c043488429060e1c4a1dcc2e712690a86169804a8087008c02182bf1576277a04ec69112ae24fa021c0430906277c1108233046e08a412084e10d86212442380730046228c4ab87cb0cc6130c48c88f5127d010e00480730312184c28940278ff61a0a011c02313ba009c1aa896a804708cc03982370882008c3fd878d05a60272011c441046608dc011804305a602764ab86910139010e011807303121f944ab836f0d22015c4ee86af0baa277a011c44100460af40398189046608bc11082290e46255c34883211276123c4ee861301a6032402184cb130604f4148404393be010c15089ad14321f84451860b112a0ee2220c02713b9008e03981890012279c24684230882008c3fd8722891b279c28b822f046e13cc1ab44618fca123c23085e487bb1a343b942c78d2229c208dc7ad07b900fe5c189dd13b6046c01f425384a614ac24682c686c70d8c3ce449d8e821d0c3e98d26892f145c30c447580aa128c193446b8522120457d42ab85562ac4081870a88cb0c742ff445986461ca2099c609026510a64ab869112fd0f3608f8529079a17f2210cc0906290fb6501872282230234101811115690b363b787ec8107020c365401b8042006c166438b93be1dbc348814e86f305c40688ad513bd09060ef86f5048108fe1fb823e8693150420f429d89ca179213fc95f096509ee62e8c7280c3279c28b835709ed008e15e851700c2008a10ec7d107d903f64f38357071503de4a380f6804f033406489fb0f360024110822f046601cc45289db13ce062450d82bd004e228c1ad890d13be07c437a8611043a012407e80ff0e1e133c13d402793ce0af40c48a1b112a03fc28980970439008e215879b004e008c193427b92f2131210ec9e70d22086415e818902b611744ab893513be228c30a86410a12167a0adc32f12ae0c1a039c07301762772039c9db13ba09ec1108a1b045e08cc004815b057e08744f383490d22086c50c87230fca09fc20680cd01921e6c1bc89570d22120c26f84cd13be1dbc331887f018e184414e84a70b3e01cc2b24379846e18021a4c21d13ce09ec216842f01a62772159c957123109ee1178237043a13ec28389e6843b) (q (ReplayFast.packedGroup 6 0x1c626583610d9a139c48f840d057a260c14883c107760efc09e845d052a072c024803b00e20ca4090867080ff092c03f879912ed1696125897911a602144c1435f81260d7c14844d78846145c1ab842509ad167629e838b87162782122c2d304d615b4161824481fb17ec07e45918fc21f8c3b786091119010e32e8042840b038c1008143040904ce29e813285c716442ce82e28aaf155c3254211884608422c4c831131a243a09fc13f0269148630489da893b27ec1084427891e1c4a0b9c17301510846169821086db0db44ef86f513b602541698499084a1dbc37a840d057a276c2fd86090302121c26587d513f6208c148869110f60504560852d0a6e285c33280e314160ccc4af851a86db277c30889da82db103402a82d306d90136026842702d90ed64f0824b02ca09ac04988a907d217e4411416d829607640b6404d81a6013414842a786ae281c1538097076a0afc3b843e1943e18242d243dd8b1a0f82136c49d04cf358c1e18818837f09c413381d3037d068626186c30342148206cc7c711a2251c136895f07ba162429080d9052518564ef876f0d22185204ec9470139036606c880312e9186e05f8c588c33279c4c783908c2b255c25340d79ac60f0c06b460b821e27ba099c9e10ede04ca303c21d0a7a0b1c4f0410f8786043a078c9df0ede198c4b280f088af115c447426584ca2782302c9e101a62182161c247058517a62f489e08bff28b436145fd803604d212ac255111517ce3ac86870c0917a612582328a87150c4f045e386ae04d22f0c9e10a7a2182279c0f5026902664ee826b019202620a7c9df0dea277c3b7814e88770d14005419b84ba1d640cd41cd9876055c1a280a90582313c6218c5913be30045f78465039a346c1a585611a1a348c279843a8bb71be43b045d998fa19aa161c24f1115034606882c28bab09c428d45cd8b9e1c8a2b0cc3b0152310c6008bef08ca0712279c33d026100c6164803086ef13cc1bb43cf92ca198c2a7438b8cf60e2a0e6c1cd079e04aa0a9c3530a821582095c1cd06ee04ac0a9860c8b7f257c3ed85539292154a2ddc9490cfe24ea2a4c5950db9115e326845684fb20f413e44578a920a4a104c5a10d5907166278c5913be07bc0e282088153055c054438f9bce371c6ea858b08ad022604483c1071d0ec64ef83b113ce263c1c845b988c20c120f9c9e7107a07ca1fec3fd082d16ce4a486288b5737bc31245978fb61a0a1ebcdc3109d0ec64ee857307610f561ea83d713e105ce42881728b0f371c2c344439af2110a2c5c9210ef1161e4908dda8017002c39745299c321dfa1fece190f890e1e70d877e864b386c3e2423192920e1a0d0c1a107f9046e08d8292801f003c11842f985f2279a0acc52913cd05260ac81488277078409d420f841e2782124c2cf049100ce0068032862b1f7c19240bf863a02fa03ec07d052105ce0b9831486e70a8c07b417587ee2ada026c04d02e9026604c83728b0b120c26b45799a0a214a0dac99b0cfa1ef40da44058506249c00d41898312101406e454b880a0b44554431b92ae0c6a21dc43b0a96114a2b9c9dd044a18444ef442b972a18ec5c9413d885604f21afc0cb06bd15be12886fe8ad3249c00d411d8626047424e44ab83c2119c25543b382d20eca2b3c4b31aad148e60485228acb04c422945598cee156224ecd0d0939062e317818a893b103c24e456185b60fa43c7455f93ce145c2118708872f0af4206839685870d741f482c28ab30cf41894433811a10ca1bccd0d06f1146e02b851a875f0ebc52983b48aab0a4c1738a8486bf02641af44359a1e10d2057c3590b7502ae05780aa80ff03240ed807e8aa305a424387ba8767121c1d940a9863a02a45f744df9802137a24ec313093a152e3e98d228a6700cc148405182e2092c122402980a200a2297ca8514050c7618e83150c0e28d423242f9935a0be2104c18b09e60822294c5510bc1148e428831489a7134c0538790879700d427e83c58f2a0f141e58a6682ff279c28b816315c205fa020c0410ebd146e02a86b289cf145c15e84e68a23279c28b81628a1b002412241c385921a9a020c76f12061bcc43f87d70f96168c30287ef0d7e01043508487038613f227bc53b01b90dce02a837289e7313c30644e38d22107a26fc1b31812181c0548bef07b112e605f862f0d122fba039c72d00e50e1e1ab838687fb069c1fe4173836605ca24ecd3d0c55114e69e8632887f34f431c443b9a7618ca20ec8c30939103e4618d2887c715e424e43798af234a21bbcc71083908266388208868f0d1c6244345868a311a1b2c3451891002e1a2800a817f02fc622431d863a188a0abc31d0e3d05260ab814886ab1bcc37885f280eb01d44f0420f8d220dda0bcc40f041d04ee0bc813a845320f4114431f863e2782119c23313c10d062a08378826704cc4f0433783be1942019c2d500650c960c78336859b10ec4f3405f80be279a129c3f504a5006e157801a84f720a41a040738e5e01ca074c0e900b2137c2a5407380e60d920f1c69104fd06ce0f1871e807f00fc63d85610366002c27b89df0e5e311c61d8b8303c612e42cb41b3868a0c7438f403f807e277a0d7c9df189e19b413d41058226022407940398ea21b8416684e311da1bd44d680390d8500fe01f8325068a0c740d784f7073e) (ReplayFast.packedGroup 6 0x261c51689350d2e06140e540238b66008a032c50706ae13ca011c9dd13be0194011808f017e279c351828506b6212442382e704361d2402a840d01aa13ca045c08b00de0e2400340d585da012a05fc08f0016277c032802313b618244ee82190b9a015420680f506ae092c135816503ba094c2fd80090996187c29a8205065e0ad40b982fc811f01944ef862d0e4628643f0808f00ca277c50c87230fc221fc34889570cc627743b7851b058e10a4389821904c2103407a82a70529023e4f380d50b5a2404047406593ba277c00589db13c2092c09f89b7023e09ac0b280650016277408f80bf02f501964f38269107a077c51683370d7a08cc4548199081a1d2c284806507f2117418782a3054a0eb4069411f827e277c0f880bf13c2077409f811f033d07c64f382690df61be4516811a83630774283806f138a07c20cfc00b0a0e277c4db835700de11740cf82bf057a26820cfc9dd081a277c3318a0b065e012409a801b124e10e4159411f98fa02fc10e8a1913ba2784068813f13be05345c187e10aae03f65b58157001630ec1a28bef063a0b041e38d1b1a0a0d2c0688d85180211944ef866312ae26dc265833d00e60b944ed80fd1ba6245416b87271b86249c08f801b033e09d4429820d0aca0f041f9873f0262182c192413f817e002c4ee89df027e0e5c0bd815d93ce26b43318a1902ba0acc47a88da82f7103402a80f513c209ac2fd84cb0a0e0774129854306ae14d41008331056a0a440b9c07f075904fe4ab83c31ac602fc19e8157001630ec1a28bef063a0b0463e83c700e60b9468d832b1a0a0d2c07781731aa60c4c133813f017e0cf40ab800b18760d145f7831d058231f41e38d1b12ae0cac682834b02e6354c189826700e60b946b183c301de27744f080d100e215846c28dd313de05ec146413f827e36146e189ef0e7e0d442b084be82e7055c0058c3b068a2fbc18e82c118fa0f1c05f8d1b0696277c33189dd081a0cf403982e513c229f415380d100e211746c28dd30ac2214c08e89ad0aea0acc1978927009212ca05fc9dd02b2096c4f089dd017e0594121851f098a0ed4118810713cd02fe4ef8aef13ce0d5c00589dd13c2132c07e81b117de2dac600846518fa30ec5c18173017d05664ef87af136e0dac12185970a52286447a86970d1a0d3c0ac4231881a0594121851f0fb6092c4ef89db0a0e0d5c1f08231092e04d420288b684b727844ee89df14fa034422a414d84f610fa002c69712ae002c1958d051ac63614247814d10322e0c4f7800502f6158421a825a85f327843b4874f0da108ce44b8a130465057650c895702ba26242d6413f86a60fa44f389df12ae149450c84b911b60be4284815d084e04fa146c3c3067a358c10e8d0510a612bc6b389c1088e0f5a0f8c1dd152106e624189ad07b506d66b183c3067a03ba0a5c31d0aaa2fba09ec8e30519002e4ed800b0c22277a005c00b13be276c2e9858d09ca046e4db8a191302179408d87ad11ee0daa005c5b30016277c1c8870713ce26b437386c31092211c4ab82cb05f5002e6e18c7d16d627844ee8b8317de06e426589df0cda052c0f7813d078e055c18e836500160da407e8dd301a2361419e83c31ac6255c33181b5099607bc07e835717de2e0c5b581b1189e186a0dacd1b05ca07c43038d05069603bc39f832513de099c1898d53070e276c5ca8b93085618f431f8635036a2a744ad4387989e186a0f8c9db0c020e1c2418b95172610ac31a895a829731f44f089dd17062fbc0dc84cb027a0f1c0ab831d06ca002c1b4841d01fa374c0ee80d11b0a0cf44ef80bf1a36052c33b86070af204720a5c9571b860f0c6b181af03960f1c1b484b7083a19dc68281f0827b055c18e8365035d04766e183c31ac603bc09e40bf9b86278426580fd1ba603446c2835716d6055c5f7831d06ca002c1e18d6318fa06c405f83c706d210741e2860708aa34146a98379042a04740a543c592ae27843ed81dd039624d20d8cb9513b62e4c31a842b12aa06c405987a3079a0afc2418872870f2fbc5b581ef189e186a0f8c0ef10a604f639f8565027906e620b89de82971cfc09ec267070d01c628b8070824b0154265840d04d6094c1ab85170952139c09e8361123e07c41e28291029606e2038c25306ae049409e80708967006c14a441794320f721c3c9ef064b370c2d8858b0d6e0e1c2598325082d0f5e6e185b107ad15564ab85ba8a5328644ed85970d1a1cf225cc847109222b44c044558fb61ec421f43519b8616c42c5858706a1096e6c2825b1382359c25781311aa60fcc3d887db087d114e40285a3149d10fe4ed83b713010ff647285ee86a3114c25983fc85f70bec1a843f58c6e171c56382ca87af213c6f2877b09720f5a1e0c3c307810f5e22a843f082d096e223877b070e105c19283d70971067e61d81728083063c4f0819f008103961fa825b01c9148e2ed89e6801f005c0b5800e8367137c0d98522897337a42d544b39bce16aa207cd0f081d11566f78454870f37bc1c344539bde14a221fcdef0c4103be077874c878310fc3aa40bf817e1df20e2c4b308a504c60988d5882e705cc0e24121824227821dfc87f0aa904f629a813c842314f410843bb8be62782068c53f01a1072e3488a8e82e705cc25c41498a7e037209ec26f0291048626589830d91)))) (q (q (ReplayFast.packedGroup 6 0x198c00189db00820c5a016c00304c61dbc33189db0c12121c2a883570a0e1bd430987d50bae0aec2f184c50d9a02e415f8907075e13842ae8418800b277c00589dd000a0144016400593be277400182630062023c2118004805b198c0dc83570a0e000c4f083210bf6018c169840d00ee10b421785c30302034c0278a25047a02c40168781049e09bc18182ff067215f203bc40d00060b4c4f085fb06420d5c28384ff03aa092428a8181144a255c12782470586244c3c082bf00ae013c248854f0522057c13887030981018e4f085fb0006054c33181b90172018c33180b90f5216044ed854901ae180c42485a1079e1ddc3b687f706f9018e4fc8183019a08f413883cf100900c600182630ede198c0dc8965011e108c48987a906aa03c406884a68017002c01889df00a3276c2c88a2880632774131800280172774005840d00060b4c4ef8263042e141c1ab83db01ca17ac28a80310ada15cc12a82048063002c4ee83570006277c13182170a0e13ec2af80058ede000c2318031000900ee01d81d109f9001600182d3081a04e43b7866313b618242438957039611cc36c80630a361aec526833b064e0a5415f80048063072c40f400b818e000c06d823b02d2277c10b89db06ae17ac17086090fb62774465841912aa01443d880d5085a10bc2388463001602cc01889df0006276c15684630476121c2a8860913ba1a6c4dd85d7052a0242018c87f00620be434c8a8500ee26ec0a281790d020f9c22c40b3800605a424382e10f4602cc24182bf120e13e4105806b035a14141e585c281ab031c00181d681230abc0b6403190fe00c4149400b8006118c238842f085a05a4243821713b60d5c2f582e10c121ec4465831510fe0be403b8093064605e4340869f0b860f9c334829b14ce02441df800b03e901de4aa87db13b618243d888cb113a03541db81c311be0b9c330807680a32774063826b0006036c028800881b72774131800281af276c2ca8663135a115a06ac7db11ca0372068c6930006121c3b789650cc61c6c10487cb09fa0a6c2b140c786ae277c4ee80d10fb60ff40e589650cc61ec400189db05c2098c304837f0ede031c49f87e70e361d3c40488050fea2b9c2bf80b281a3000c10b826280a70d5c283800305a6128c02585e30e4a0cd415782a5010a2564029849a817f23c409d85e28153141c00184870aa2198c1598691124e1b6400d85d70bc5023e1ab85070d2213d41458957029d01fe2e78a4a80c71a4423182350d65011e22e81290009008e0d98346801705140cd4005855a02ca001c9df00461f9400189e7000a09a437d86f9023500164ef800313ba00140058003020e279a005c39702b9001600589df000629f41e18d6302ae30ec1a289e702960b046a980230fca16cc3918aef043a0cf41688c7d1a3634146c28073078e1d141a582151b860c4c39f826713de0d444e08d67095e1584429400380461f94001872313c1000e2d980230fca1c8c00581dd00460b3c00282d50362277406882530496000c3f289db00c605941f085e9008e1d2c06983f90c6206f40e0879507aa0a941ab8a2e80c731f44ee800302b2002c01181dd0a0e0b3c2d2800313be255c4ee824b0fca276c19583070d1a046c5c1829b09d205040ff8091141e03f2002c0230fca000c4ee80d10299000e01187e500061c8c4f040038006277400585fb03ba0d5c28380230496094c16a82cf09d2260c0a080470b66285c4bc8991000a036c17782f3091615f2023c26f0a6a018a002c195008e0bc417a8a388007023c1ab89dd081a002c125850703ba17ec01184e9028207fc1c282cf13060b5403f8a490fca277c4ed899100060014135812507c201543ca80630292006c157892705060ca2002c157001630ec1a28bef063a0b0421d89dd0bf6008c2748141059e260c12582f71a0a0e7c1ab840d0a0e07740ff837b189e20444bc82d500fe034419e82530fca277c60089570e46119463e81210256158429a8455127a0c1c21f837907c601c40e6882f134e06d46e9884309ba0012047c0230fca255c53040638d92002430f402393be018c4f3802304d228b437d86f90235008e03189e713be276c107808f004616cc16f408f8016018c4ef8a7d0786358c0ab8c3b068a279c0a582c11aa6008c51885cb087630042d98aef043a0cf45f78d1b1a0a11941cf8c4f03161d143068dc306ee0854143855910a6099c257843701ae359c1a889c10886361438e84b907e60a142ec406380c6276c4ef8023011e18242e6408f817e16cc16f40638046018c4f085b305bd018e4ee800b13c2077463e8507004628c42e589df02ae30ec1a28c010152255c2d98663058201cc19e80d117de16941e38d85049611941b08979189e15846e98dc30d2e0adc306841d096e19ac682840f086a07141e0873f011e056416b83f311ea04c408789ef064a018c49a408f801627840ee8507004616cc2d28dc313ba03446c28c7d02ae30ec1a280a900e60b041e38561083a28c46008bef08ca172c627860d0cd6255c12589790d2e12dc682840f086a07141e0873f06c2374c19e811d04ce03e404789ef1a36354c14640bf93b6182415889df12ae16cc33182190e4618b4348876f14321f844a0871b08961aec06381c90e9e1b6c36f85450729023e00585b312ae277c4d68831131a) (q (ReplayFast.packedGroup 6 0x1dbc308803f04a200f42c1851908ee017201fc76f0dc2252401f87be8097277402589e70a7a013426b404b93ba0ec4011869101760fdc4ef86e10ede1844027804b04a200f428c858308ee01763b7869107ee18b41b9807e809f0ec44ef86e1009a279c29e83570102170c12485850c290136027864680971dbc37087bf0c1e13241f6403f8c1e0a72011c9df009a008c03b85d309ca163408d402393ce018c29a835707ee277405d8073007a09440828253009a255c195802300e21b3428b827f04861a5c24788e70146172414a805d013e0c143858381088a0182011c9e713ba0d5c1d88c0100e62fbc5c183d90046137c1fb80bb007a0944082866d18fa313c0d783c7007e07bc58085dd0b9623a40468507098a0a941c9403f809a255c1958d05007e0f8c0398dc3067a374c1e18d631b0a0de4077804b0e7e346c192806513de354c136406393ce2774331808106ae02ec129803d04a20fdc206806305460ad416780f7056e289426381df04de06fc2458339062102060f4834280ff260c01e825112ae12dc22583070232015c07d894c8097255c6c28dd3065634140254077844a2772039c04d0b6501961d8858d14320b2433189570fb61ec41fe827f0fe6090c1fa84bb153e1a5c247894515ce028c38a876d0da608240fc864f0bce227a031c0bb09960552026c9e702e214f428189dc8063277c29e83b104a205c401889d1096900d601a89dc8097214c08e4031852e2a4c018402d93be195c549802c808f126415e8a0a806b04342ea810a8063277c38c866302e209442e8853903be07a40f385710dee1a9404d848313ba21a4235402d8e2e093422f40278176277200dc24b02e214342cd400783f6277a002c00513ce000c00382d313ba006c4ef840d0aea11d200dc01b13ba00144f3800306da277c1428849108e1f2c4ab814e8037006c4ef89e10496277400384cb000a279c2fd800305a615d401685370a5a11a42378a0b0492038c4118027052100b64ab800513ce000c4ee89e1099617ec33189ad001e048424e81df0f42000448c84c310920b2c47a88fd0f6a0f7a013c141142d006e4ef80050c31003e4f0824b02e22892003c9db000e278400289e713be0a1442488470dea0a22003c00513ce276c4ee8007001e182400d89df135a1bd43318a7f08b61ffc001855105be00b409a85690b01006e00189dd000a279c003896506da279c4ef814f135a1bd434781a0801f001c00289e7131a20c424a89de800f16fc00289e713be26b44ee800302a6001c016855105be198c2c089270036003c14a840d057e1fe4401802701d9003e4aa8912800f31f40ab800513be186461d834517de0c7416083c700e627740188d530006054c6c283c31b860cf46b180350ac2107410a873f087a103c189826713de000c2968537000a279c4ee80311aa6132c125817113be18640a98d850bf60f0c20682d31ac6276c234846f0aea03641248d0510460a4421a85670282003c6b38a171382038c00383331ba6113c28980ff0202143a01ac9df0cc6259400289dd0996092c001817113ce26b42fd8a25024212740ef8001099e246426187f911ea1e844248aae806316d44ef402d8bf6000c212804c804f025c1144007888e370c2d8838e800b000c4ed80050a7a278430489df077600b40138003000a29740b480310492011c0f08007006a014a023c0270006001452e8069005a277c29e89e113b618242888163090602a2018c9db032200b400180050a7a009c03483570a0e14ec52e851102c6120c0184035806a06ea018c9df13c2133c3d48062805b000c002853d13c2009c06f80270006001401682d30a7a277c29d89dd0d5e106c15f82af0006121c2a889db13c21824331869112ae01fc04a8917137620bc43f8923124a175c17185f4805b000c002802713be05a43d880030a7a27843488030804f276c00180050a7a278430485270a62297401689df0b3a121c1248047005a000c00280690a7a276c4ef859d02660b4c243866306ae141c4f0860914ba14440b1848308f21a4416382b313761c4c49380270bf9011e4f0876f06ae141c0ef800714e61f54276803509fa06540f6840b013e1c92016c9db0006001429e802d0716277a016c00513be000c29e853b005a276c169866313c21dbc243860908f211a44ab807f012a173c348844b103e1aec417887f09ee06244dd8057149a1d1c1b78046805b27844ed86a712ca1ec441983550511002e001816903ae158c0dd400593b6064400189db13be2774005850706ae0014016804b005a00144ee800300ca10b4217823b0c09012e20d82d3081a128c15a82af0096178c09d860500ee0f6c2f585150736102c04280810842034c122407793ea276a032c077001600b400289dd0476019203bc00305a50196283835709fe14540ea800313c221840be80cd04ca2894127807708fa124c03284a080ef0d5c283800308fe177c032c1d308020fc409183bd017d00b6002800b06ae141c4ee80030aa2098c0b4857300de00b420d82d3081a01540eb82af00ca15b4217879503760c0417f803506c6196a016c00313ba098c00289df001606e41ab85070cc6259401683db09f6189c216842f0f520d7c1f7806392ca1dbc33189db0c12000c0b484870aa20104018887f0f9619243ea81f70bae0aec1be403192ca) (ReplayFast.packedGroup 6 0x294002808d0056277a00ec9df01b200740ae402b821e013c22d80be803f14744ef401980321a4402989df0a3a03643b780ff003b002428e810f0006096401e83f7011a00c422d80f3117e030c03b808114fe0a8c07682bd0e4a016c015815b00d20e64006807a8033017400f801d003201c405e835b026a142404089de80e30a144ef405d80ba09a428e89de80bb01743e8809c80bb0014243803d01b600142de83f680a7031408589dd018a00142bb823b025225543ed8167007a0fdc029807113bd014e072808d06b60ef407b8259007a0b6423d88e700ba014a07bc3d301ed04a612c8141122103de046825900a6050c07b88e7107229cc4ef40e5811e277a062c7db01ca03140f140b980960012050c03d04b2028404683f7069a0882025c04b13b6232c266407b8182005403d40a18022005c05c4013802602844f0400b8846002c0bf4069807a01a2068c10f00160342092c4a302d901fe126807e8233043c08c4123849a134a078c1dd01e1048608785f68197149c0654031800600c44f3411f801609e208ec023139d046e16980028097012c0014023804600e2016c02d0071026e005809a81b7036c4f3404f809e279a06cc0d913cd04662ff89e6821f26b44f3410d9062279a085caef13cd041e13e89e68207002c2af41018016144207fc49f13cd03f6005823680bf002c02f40fb847e279a07cc98d13cd03de26d89e681eb19344f340f1801617c2077ca2d13cd03b647989e681d720dc4f340e9908e279a072c37113cd037642489e6819f1bec4f340bd9062279a04dc9e7012602f44f04065800624f449a86970dfd009e295825e8017002c001806513c20fdc01e802680cb0194418809b13bd0196005800301aa141c046827304b20d5c4ee80cf0042123401e80530752019206dc04f13bd033e00583f7000502a64a4857a80d313a44c1894c80cb278402789de80a724b4275400b80162772010c0a90719002e03289df00d2098c0058021019e02dc0ce834c8017276c002804b03ae1624217827d0016014a067c06500d210b40eb40ab81561142032c0cf13c2277c3b786f509aa0192067c06903ba033c00789dc81b3278437a80d78ede107a06ac02d0071033e4ef86f5135a084430a40c5817a27840628171063e07640ed82eb0a821e841ad83eb0f86277205ec9dd080e031405e80cf13ce0b6c4ef876f0dea26b43618847109222bc3e583490ca5034e25e85ae81a3120c1fd80b70b85033e06282db0a7623244ee40cb890a2a0a063c25902d2175c20840c5800a012c4f380c50096001426889de818b2784134834113b9012e049853b0095026e4c689ad0135030e4f3823f010102fe39284a3054102e623382408147141428080a2814f077405389e681670c3415283350b71029e0ef80a70d8502c62858203026e0e32054c1030865029e4d689de814b20f44f340a387fe0b72039c5c5015e01ca050c00d002a1b3a04fc7db12be1eca013c003004e008c0ee824d0a0e023436b80f300da27742e481150745026e37a89868127277404981530005024e20382d107c9024606189de811f279c4d68280810302044f3408592ae280c2a94081935a0e0a038c9e70dea26b441886c280bb121c2e04031809e27844ee8023049a26b401881df03b2076c22d805d09d221f2018c3f7009e27844ee80bb0046093404683a9135a234c284845b0d7a28b41ad85e501ee24bc0a180310add013e027802d0071013e37a800b0ede1a4404089ad08b601c4042808d13b6182444389570fd6013c2cf4085935a1bd422d89ad0dea185c109814303f9020612e8259110e276a03ec0a5014207f2038c6f5135a000c22d8259011a01c4016844d11a501c600186f50ede1a444d6807100460212038c003011a1bd44d6845b0006096403888d30d2226b4140808110921bd400182590d2222ac501807d0f6a08b40a2864d132102060408936810b1b0438286c48103123c001890d007a0aa2005c6f5135a00840058003011a116c4ab808105021b14423884905ce0ee42bd89010a5d0206001802104b21134469405d811a234c36b882314fe17b4246402180ba00e2005c6f5004200744d6800b011a1bd44d6845b0101002e4ed800502d2116c1138069001627d416f400b93ea002c24381e5074a10c2040c259028607f4109861680e3029c0384061891e251c4a4803d00c101fe05d822e80fb27843b7806480ef008c0ec821e80e7208c03e4071815a07f2032c4e313c1018e243803d03250186184845d0286239c0c3820680bb008c2b989e08097012c4ed820f13bd012e00183d100ba2784025869112ae053a02ec36700060b6c4ee83e90812033c06585c30cde13bc24182a30572277c33189571225013e00281df04c1012e4ee835d07d2000c16d8487012610242c780cb0b8500e600180390096098c4ee404b93b618444ef403f8b26001201cc1f3000900b601189e10ae5008e011802d0a7e15044f389df135a12e416640318546260a016c023018a152a011c023005a1a444ab800913be184401c8119082e0fdc01e825102e2134c01f402d804600b420b89de805b013c011804b0a7a05c410883c913be1b9c4d683dd063600b434a82490061013e011898f107a27344ef404b8c32277a01fc19705a603a4075402393be008c4ee83b100961a4405d83f70dc2))) (q (ReplayFast.packedGroup 6 0xd5c4ef8011000e002c00e401193b616744db8663020607ec20d82bf12ae244a004c0d5003a098c00489df044a13541ab8507000e05a4000869103221b6402f806f00420eac092400b847212ac0054009803a001c0008009000e00740008239016e04a40088290801302e41cb841b057e26844ef4007800e0054009800912ae00742438263049605c44ef866300a229340134007803a004c00080170846001a00bc01d0a7a047a00ac01303ba007429e81cb0012000400a8727002e1174156801b136e277a00dc01b007d005e00a8013003a14f400b8463023d006e29e81dd0122006a00bc01d00020b4c50582bf1342277a00ac01d0422004e4f080130ede277a009c00913b600544f0860903221a44000813d12ae007416980d50ab609743a789df136e198c2e7851b0e96141c1fc87f7019612941b58865057e07ac19384130409002611280090026035400e803d04b2121c0c883f7005a16f2009c015000200740128262801702341ab801d0002102c28383a100bd002616389e1001214f400e4009858e278412581dd13ba289434b894701f90006000801d04c62772000c9dd0012007424c842305a6002c34880050252255c12c82bd13be198c28b876f016e1034174851b033a120419980010556151c0098143002e1aea005c01d0052002400540299436277420686090012007424c82bd0a2e108c00280d50a0e02341ab81010d9a08ac12c802b09122af40148720805701f40554009803a001401581dd001214f44ee808d023e0134334402b93be00ac224867b024e05840d1860f00e9004e00e82d3090e0964022802f08ea255c2b58012805f1e54063402b803a0b4c0028129007a121c348895704b2277c331876f005e00ac40f802713ba02dc20682e9033a170c24082b50a9a00c4000801d000a0ba4206805713be05c423c846d088203440bb880b08a500c6473803b052a0ab4018806a80271a44331801d002601d41aa8169008100be00e8005025200f4243895704b2277c3318169032e0cfc0d4804313ba007425189df000a02dc2068045033a1104000817700820a4a00bc1c900c5005604d801c8023005400880170cb600bc06f89e1008a2772017c4a3053e10b416c85510446121c2c783b3028614f414a89e1004a2772016c507095900764ef800d003a00bc016869501f203ac320402d803a00b408c8710805f003400e818f034e04b2016c10d0019009e348876f0d7500764ab801d13c21a4401387e31269009e01a801d13c21a444ab893b091e03543b7802f0cc6000c1f684f1150a1b0404a81470d520a3c01586bb103e0e5413b80d30b51007600e8099003a16cc0b28003007a00d40178957005a1f943f08a03058a123c498833f034a010c2a18535004d00b60018957005a000c126814100c900b629980011301009e01e8165126206a40d581c104ae009c16f803312b2028c071845d010e047200ec01d0b6600dc00180b713b9007601a8957005a1a5c34682cb140600044ee8003049a007430e403380661bbc3728291056a0e7201bc00309d21184377403592ae0cac06a80030882077414d803d0a0e02341fb834d09d20c344ee80bb00fe00da018c48312b500be00687db005e024c3d8890b076e2774112402f83c62782016c02f0fca00b2017c27f12ae12dc001832d007a123c2d9800d14fa198c06a86ef03ba09344ee80b7081a02ec43e8291006a0ad40178143009e064c35d86b9038e02b413884d900ae169c29a8117021100be22e832f0616012414f8294805b255c49a401380262782012c9df004a015c02a802a804b09642b580870226006406a80a1004a277c01e802d082a025c4ff85ce805b0fe44658644804b209c525874b07f2039a010c14301c1003610e800c80271a4406b400d8042017400183f7002600b401080530062096400682a3061e117402c805b13bd00364f0800307ee00f4009830d001a0094016802100a600c412c808d13be043c017821f0282116c37f80ef0bc9016e046810f0c820444284807880b30d6c044402f8522171414c802f01e6048414a850900d9004e0068025000609643f284e902821bfc2f2400d80060fdc01e80b306b2000c0188053007a0fdc010805d13c200b40468259002a03040798025002600343398151016a020c0588067052a0164097805b09fa19fc054405b891606da029c02100a6076c02e89e080a7077c010805303b213a44ef810f0d86008402989df021e0764012800303be00c4046835b08b6123439288230b8a00ba029c02113c20172018c031004300b4283800304b2023402988d3000600b4283808d07ee2774050848906ae0082029c191044a2772012c697004a1f944ab8934804b000c016805b069a141c12c83f7007a01a4012805308ce12ac045806080d300b4283800304b202341fb803d0b6e03cc0c8806d11a60186201845d031a073a02dc05b00bb135400c405b93c2018400183f713c2017402d816b02de0a8c057808880c3260c00189e100ba016c0b5816f002a01ca02dc003006200f41fb80b302de0a5444d82a31046016a02ec6970fca1c4202dc02d00060fdc34b8259011a01842bd40318062277a029c08d0a0e12ac469404f82860c62015c69106e900760a080648033006400e808f13bd007e1348004803b014c06e80e905ce007c00e80bd06b6) (q (ReplayFast.packedGroup 3 0x92000c00113c2148400c400193ba000400181528003277c4ab800500220004009801f001e007433180090b320acc16588f507bd003e4ed800f0c120062007c003000a276c00d80110002004c284801f03be277408d803913c2003c12585370a5a08140234001800212c200cc001003100960008018803f000400f40218002043a00ec0010a45006e0008106802f000407d4015800203d2009c0010d79004600080a48017000406e40098002033a003c0bd0003277400e8001000e002400580110096011404f89e08023002c0048007003a000420d80df07560e9c4f085e1019a0324078400b8012001c00e80010a0e) (ReplayFast.packedGroup 2 0x27740008007000a000c011824d011a002405388d2801300144ef80210a12004a003c00107ee000c04680bb000a09344ef8021000e172415280170025001e000800307ee00f403f400593ba001c001835b000a002c4ef80150109001600080bb07ee0234006824d02e200f408a8123020a05d2001c9e109aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a40800000000008000400000000000001000a0a0000060200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a40800000000008000400000000000001000a0a0000060200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a40800000000008000400000000000001000a0a0000060200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 77, 79, 85, 87, 100, 158, 175, 219, 226, 229, 231, 235, 250] 0x40008a40800000000008000400000000000001000a0a0000060200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
