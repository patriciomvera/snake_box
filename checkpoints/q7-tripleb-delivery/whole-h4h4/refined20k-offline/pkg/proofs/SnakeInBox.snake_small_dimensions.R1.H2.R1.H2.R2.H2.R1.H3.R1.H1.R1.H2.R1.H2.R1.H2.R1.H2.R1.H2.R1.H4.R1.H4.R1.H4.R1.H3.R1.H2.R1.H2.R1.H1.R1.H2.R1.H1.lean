import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16e2bc548a7)) (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c437851) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x12e25449883) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac658ab)) (.fork (leaf 0x106a0b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee19c31847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2844e81d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da2f4568a5)) (.fork (leaf 0xe615c29843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d439835) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea1b432863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b61742d81b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14622c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d62bc558a3)) (.fork (leaf 0xe214426811) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431843) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f897) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1d42a845) (leaf 0x120890))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc33857) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee2dc53897)) (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a2444688b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da394568a5)) (leaf 0x10e1a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15e2b45588b)) (.fork (leaf 0x1a21842884f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xea1cc29833) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842e859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1aa25449815) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822c457891)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635c69853)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xba1642a815) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023045e8b1)) (.fork (leaf 0xea1a432845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b616c2581b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15226444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844f899) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe616c2a853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x79072)) (.fork (leaf 0x13225c4a889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1021fc3783f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee19c2b847)) (.fork (leaf 0x1be27c4b81f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1de3b4758e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d636c6588b)) (.fork (leaf 0xde1a433863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2744d895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722a453889)) (.fork (leaf 0xc214427849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae17c2b817) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021e434839) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1642a853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d6394718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca19431825) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1b616c2984b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x18628c41803) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21b43584d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f89d) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d62bc5582b)) (.fork (leaf 0xe615c2a853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1762d459893)) (.fork (leaf 0xf21642b849) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021f43d83d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x133836))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda19426845)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de2c45782f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1dc39857) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10f1c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba1542681d) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2744680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1de3ac578ab)) (leaf 0x388590aa14c29051822))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 87 [88, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d62b4558a3)) (.fork (leaf 0xc214426849) (leaf 0x11b806))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642b855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xea1642a815) (leaf 0xc758730c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ea1d432835) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19631461883)) (.fork (leaf 0xea1b432825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0d40e815)) (.fork (leaf 0x17627c4d893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16e2cc53837)) (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13623445883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x14227c4e89b)) (leaf 0x14227448821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2c45682d)) (.fork (leaf 0xb615c29843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1101df)) (.fork (leaf 0xf21d439865) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b617c2e85b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x2022043f861) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61b43582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae1642b853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac658ab)) (.fork (leaf 0xee19c2b837) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd219c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7a0d416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16e2bc53827)) (.fork (leaf 0xa213c26811) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c428831) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822e45a839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae15c29847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021e43a859) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2744a88d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da2b45288d)) (.fork (leaf 0xe616c29843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea1cc32835) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1d432863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x13e2744d88b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722d452895)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0xba13425845) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 83 [87, 91, 19] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d62ec578ab)) (.fork (leaf 0xb615c2a853) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822f45689d)) (.fork (leaf 0x1c619c32863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21642b819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x104a07) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20230440841)) (.fork (leaf 0x1be2fc5089f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de2fc588af)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea39452865)) (.fork (leaf 0xf21dc2b837) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d81b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21742681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1622bc568ab)) (leaf 0x16629451883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 87 [88, 95, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15e2b45582b)) (.fork (leaf 0x1a21c42884f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc39853) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842e821) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744c895) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e22c457891)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xb215422815) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da39471865)) (.fork (leaf 0xea1942a835) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x202304588a1)) (.fork (leaf 0xd219422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1722dc53897)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1922a444809) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1c22844f891) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 85 [86, 87, 21] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2c45688d)) (.fork (leaf 0xe615429843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644b889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642a849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2022043f87d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xb215c29847) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1101d9)) (.fork (leaf 0xde1ac2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3cc6a8d3)) (leaf 0x16a2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15e2b4558a3)) (.fork (leaf 0x1a214427849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2744a893) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x123896))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2744681d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d432835) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x118a2f)) (.fork (leaf 0xda1a432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x19222424809)) (.fork (leaf 0x1762744d893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea2d452835)) (.fork (leaf 0x1b616c2981b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15224444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee35c63897)) (.fork (leaf 0xda1ac3282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e821) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1a615c2a853) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619431843) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x6704e)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf21642b819) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778ed)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe15c27847)) (.fork (leaf 0x13e25c4781f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de2bc5588f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121812))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239464869)) (.fork (leaf 0xee1cc33857) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x130830))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742681d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2444788b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2a4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 87 [85, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d62b45588b)) (.fork (leaf 0x1a214426849) (leaf 0xb8569236))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39863) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619c32863) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x5)) (.fork (leaf 0x16e2644b893) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1622b448831)) (.fork (leaf 0xf21642b855) (leaf 0x124898))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1aa1642a815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc39857) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1d432845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xfa1742d84d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19623445883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1be36c4f89b)) (leaf 0x1c22844e821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622b44682d)) (.fork (leaf 0xb615c29813) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1d439865) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61742d84b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2022043c861) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61cc2d853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1ae17c2c857) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0xde19c31847) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc728e3)) (leaf 0x15e2a4538a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16e2bc538a3)) (.fork (leaf 0xe21442784d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c437831) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f22e45b839)) (.fork (leaf 0xbe16c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16625c49883) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822c4578ad)) (.fork (leaf 0xae14c23817) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e43a869) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635469893)) (.fork (leaf 0xce18c23827) (leaf 0x131832))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2844e81d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2b45282d)) (.fork (leaf 0xe615c29813) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc32855) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xea19431845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea2d459835)) (.fork (leaf 0x1b617c2d84b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd219c32863)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1762bc5588b)) (.fork (leaf 0x1a214426811) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1822f45a89d)) (.fork (leaf 0xce19431823) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x87)) (.fork (leaf 0x16e27c4b893) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x16e2d459893)) (.fork (leaf 0xc21642b849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac5686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21a433849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1be2844f88f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa15422815) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da39452865)) (.fork (leaf 0xf21dc33837) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4d81b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21742a84d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2444688b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2dc578a7)) (leaf 0x14e29451883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d62bc568ab)) (.fork (leaf 0xe214427811) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439853) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f4768bd)) (.fork (leaf 0x16a2744c895) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822c457831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21a433865) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa1742c855) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d432835) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca1d434865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xda1341680d)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1722dc59897)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19226444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43284d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844f891) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da2c4568a5)) (.fork (leaf 0xb615429813) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x1422644b889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21842c855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61b435863) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613425843) (leaf 0xa213c2684b)) (.fork (leaf 0x1be27c4781f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0xbe1642b853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfe1dc33857) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d636c6584b)) (.fork (leaf 0xee1bc34867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf616c1d81b)) (.fork (leaf 0x13a26c4681d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x10315d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfe1bc3582f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2d4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe214427849) (leaf 0x11a804))) (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61d439853) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2744a893) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822c4578a9)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123816))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e42c839) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da2b44682d)) (.fork (leaf 0x1aa1742a853) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d432855) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xea1b434865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d81b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13224444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d62ec558a3)) (.fork (leaf 0xae15429813) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x6604c)) (.fork (leaf 0x16e27c4b817) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642b849) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4b88f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2bc5588f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1dc39837) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e2444788b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1722dc5a8b3)) (leaf 0x16a2a4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 87 [85, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d62ec568ab)) (.fork (leaf 0xe214426849) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61cc31853) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023c460881)) (.fork (leaf 0x1aa2744a815) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1622b454831)) (.fork (leaf 0xb215c2a849) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c69853)) (.fork (leaf 0x1d21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1622bc558a7)) (.fork (leaf 0x1aa1d42c855) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21dc39867) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca1d436865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xba16c2a81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15623445883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23646b859)) (.fork (leaf 0xda1942682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ba36c4e89b)) (leaf 0x1822844e821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da2c45688d)) (.fork (leaf 0xe616c2b853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1181df)) (.fork (leaf 0xf21d439835) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1c61cc33863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b61742d853) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2022043f841) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae35469893)) (.fork (leaf 0xee1bc33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x17a2844e88d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac728e3)) (leaf 0x1ca2b452825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622a453889)) (.fork (leaf 0x1a21442784d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1722d454839)) (.fork (leaf 0xbe15c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13a2644a893) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae15c29817) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e43a839) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2744a81d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2b44682d)) (.fork (leaf 0xe616c29813) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19431845) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12222408809)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b617c2d81b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e638c59873)) (.fork (leaf 0x18624c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110619430))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4e891) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d62bc5588b)) (.fork (leaf 0xae15429843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21842c857) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021f43d86d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21e434867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba15426845)) (.fork (leaf 0x1be2844f81f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de2c45788f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39867) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1da3ac568ab)) (leaf 0x16629c51883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 87 [88, 71, 119] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762b4558a3)) (.fork (leaf 0x1a214427811) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1622bc48831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1cc1a833)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1aa1642a845) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea39471865)) (.fork (leaf 0x1ea1d432855) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1a432845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d81b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2dc59837)) (.fork (leaf 0xc21742d84d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x11e23445883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43284d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1422744c821) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da2f4588ad)) (.fork (leaf 0xe615429813) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x10d1df)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2402803004003004)) (.fork (leaf 0x1422644a889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21e42c855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d479873)) (.fork (leaf 0x2022043f879) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xb215c29817) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2b84f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14224447889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762bc568ab)) (.fork (leaf 0xc214427811) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61d439863) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1762cc5583b)) (.fork (leaf 0x1be17c2781f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x1ba2744681d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa15429815) (leaf 0x11f80e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d42a835) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19224444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844f899) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2b45582d)) (.fork (leaf 0xb615429843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619431823) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6a054)) (.fork (leaf 0x117197) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21e42c857) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de2fc578a7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x121892))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d239454869)) (.fork (leaf 0xee1cc33837) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17a2744d895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742681d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee3cc5b8b3)) (leaf 0x16a2b4528a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 87 [83, 95, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1762bc558a3)) (.fork (leaf 0xc214426811) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc29833) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c32863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a819) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4d897) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1622bc5388f)) (.fork (leaf 0x1aa1742a815) (leaf 0x120810))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc39837) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b42682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17a2d4568a5)) (leaf 0x340380600a113c26048020))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da2c45682d)) (.fork (leaf 0x1a616c2b853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1d439855) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2d459835)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x12622c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d61bc3584b) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1b235c2c857)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c31827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1941a825)) (.fork (leaf 0x1ba2f45089d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c437869) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x16e2a4538a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x50a19dc7b717b21ee219bcb25127a1d1c3db433595fe2cf2098c8b9116e050a097c131025e23c2199c25d060d0cbe59488f117de23a2193c25106110bfe43a8be510ed0be657c8afd16790bde12582f685170a2c59742f78c8a18ca17ac99911721d3c38242ef932e050a174cb2d05be2ebc1fa42df87f22cb216dc1570d190b261d783a902810b1e2b2856d014e165c0a242c596522c0447342c3829a22b43f787e8857f068c2c242b18636094418642a9829a1fbc40c87e8854b0914188429d86222e741854297893e126c0a242958a3e18da148c66f0c550a3e50c8a1516790a36222844702810a2e09d89af13ae051a13ccb290ce202bc153427795ee2b9c31942758ce218aa136c97712f6050a135c62b04c7110c220814084bf2ca41588b85055904ee59789ab027626ba121c437086a0502119c3ff080a0512118cfc71fad06ce0d98e20845f06cc70f422d83663872114c1b31c3508960d98e1882bb057469b421f82ba34d210ec15d1a6508660ae8d30842f0574697417382e634a210ac1731a4d084e0b98d24841b05cc691420b82e634820bac1751a1508260ba8d0883f305d468341f582ea34120f9c1751a0507c60058cfa83df067465241ed833a328a0f5c19d194107a60ce8c9e83cf05c4641417782ee31ca0f0c17718e105e60bc8c64835305e4631416598aa06a40b28c4683b706a462141cf963e259a05bcb21016d0176590805c839b2b9c38c88d0838f10f40a041c3965a17ac0e0c39107e106ee44087f510a906e63e987d5167906de0408140836b052c38789830e0906ce70a80011c2d06c65278a51028506be37481ad83ea215a0d3cb2b07aa01541ee41a5964e21545e78852830331ec63e809d8e36027459740b58e5602d4594417599fe053468041739a3a347c0b7c805034a2ca20b0cd0d16fa343a0afcd391a76073440a8b2682bb34ac0a88d2c82b733ac6748b75197d002e0058ce519a5002e0d6815f033a329c0c98c99030232240bb8c7902ea05740b0816f02e6056c0058fd51fa63022005c00b182d056e0ad8c2482e705cc617416f82de30f20b0c161189905760ae8c5c82eb05d4635415f833a064c0b8817702f232ec65e8cab194a325464b8c8d190a31cc63281a702ca057c6228c47188230d408f8c32834f315462881a6835b06740c98171199e334465f81ab196e329464b8c8318f62d7463e41ab997e32a45b68caa835306a46188149186506a60af8c34834f1ea4592419d9936053c64e419382e206046434171832606740b8816502be315c62c8c51188a311c6208c35023a30ca0cec17918cd064e0bb8c74830306040bc817518d106060bb8c7682f3317c0018c6082ef31b40a58c6e82eb05740b88c5a82bb05840ae8c4a82c305bc0b08c3a82df05cc0b78c2c82e705cc0ba8fd31fa2301a0bac00b182905ce0ad8c2282e305740b28c4882bb05840ae8c3882c305bc0b08c2a82df05bc0b88fd11f9e30120b8c00b182505be0ad8c2082cb05740af8c3682bb05840ae8c2882c305840b28fcf1f9a300a0b2c00b182105860ad8c1e82bf0574613815f02c23f2c7e48bfe82c3002c606415f82b6306a0aec15d02be3f347e58c0082bf002c607415d983a056e5908c1880172c74605400980122f34005415980122f2c005415780122f24005415580122f1c005415380122f04005400780122e940054005800a2d340034151800a2d2c003414f800a2d240034003800a2d1c003400180022d14001414d80022d0c001414b80022d04001414980022cfc001414796462c7c59c414596422c7459b4143963e2c8c59a4141963a2c84599413f9612002a09eca43001504ee4b6800682732564001413792aa002a09ac953001504ce404800682631f94001412f8fc6000a096c73f000d04ae39d800682531ce400341278e66001a092c6fd000d048e37b800682431b6c001411f8db2000a08ec6d70005046e00386d30009046600386d10009045e00386cf0009043e00386cd0009042e00386cb0009042600186c90001040e00186c7000103c600186c5000103be00186c3000103b600186c1000103ae00186bf000103a600486bd0015039e356800881cb1aa400440e18d16002206ec68900110366342800881af1a0c00440d58c060022069c515001103461d28004819b0e8c00240cb87420012064c39f0009031e1ce8004818b0e6c00240c3872a0012060c367000102fe1af8000817b0d6c00440bb86a60022059c351001102c60dc8004815b06dc00240ab836a0012053c1b3000902960d88004813f06bc0024095835a0012045c1ab000902260d480048107069c002408182ee000203fc173000101f60b7800080f7033400240798192001203bc0c7000901ce062800480e3030c002406f81820012036c0bf000901ae05d800480d30204000406780fa0002032c07b0001018e03c800080c301dc000405b80e6001202cc06f00090156036800480a701ac002404f80ce0012024c065000900c60318004805f0184002402d80620002015c02f000100a60168000804f00ac000402580520002011c025000100860028023000d007e0028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1fcc456857883bb077459581df01560fe2135c66d04d51766338826a8b9b0c640c7828089f33b6c76e845b09f113be0a587110e09132e33684ee88db2a4c2fd8b2c82f70534291818502f5105e57284ca88270adc0c4841708250d46214864306a22e7431a440f829211b21d0caab0742163a1e6c14b015e02121b4c14b081d065e59481970799000600083710a420da22e4c14d03a2067c0bd400980122c622e1c14b06a50bd60a582f486ab0d5459241bb83762c9a1a5c1f106950a9618d82a48b6b01dc035848e8b671e5c5e9879c8b5f282c5ee8a108b5b0c245c5830c8b4f18cc5de862e8b4b18d45ce862e819f053c06745a391de2ca22d0c00712ad119e2338b2e82b30564355459f935a2cba05bc0b5016d167600083688b2326bc597458380061bfa28dc14d02f511962328b2e88d311a4597446b88d62cba237c46f165d054e0a9851a8b030544405457b829602121eac3d5165500ce0a4803287a70f4c59543a7800a0e9a102c205164d07fe0ff8b2680eb000c03a41fb83f62c9a101c203164d15e60a687e885570aac59442ad855a2ca21aec00706b90abe1578b2887e70fcc59643dd87ba2caa1edc3db16550f5e1eb8b2a8aef21545934575909e2c9a2b9c15916290fee1fd8b2c87e30fc4596457182961c122b4c7c1164915663db8b248a8f1eec592454580121aca2a1c59d0b462cea0fcc2b705a60d8a022c045165505e60fc817919e633a467587cd164915066548765195505e60bc8cd283fb07f459343bd877a0f0c0a0453f8cf2068c0ba453d9ada22246b7452b8a56050229ac9e513da2cf2262c4c518a505e60bc8cdc890312047cd453389023e620c0c18118fd11e623c8c8e8a4b2cac020805b07ad14661d58b2c8a2f2a6c55083348a2b2a6454e83348a273dd42fd8f768a2309fc5bf82828a1f17dc2f38b3a8163063405882808a1b3a242038e8a8a1736fc47d8dc08a133b6c4ec8edc8a0f282c09c83d0818b2cac1ea80c507ad140e44b8241028e00140a244ff9bf607c46fc44fb9b9a373c6df8dc11b662e846d544f993ce2cf21ecc3d9165513be1c8858e89c72cac1ee8b4f07b11386146863689b70dec59744d196520abc153858d00da1032267c1a112722ca2265cae715d62cbc1bd856489930dec32a8564898f0ddc2cb856887ef0dec3218564867f2ca415a82ae858b2ca439482c48413206440e814283e30cfc5948947164907b6190830883cf06441d941ab8de606761fb8b2c832720ac416814282eb17e4226417382921b7a0b8c8271042050a0b0c98312fe050a0aeca0d17e62822005c161041205740b981771a3605d40f681e7001605c40c9819d19f633f40d581f1195633ac3b58c7c83e3320c64b81f1195633ac646879f164907c66528c93194632e46658cd319c1079e0f38cb303e2056c66341ed83e2056c0f68ccb19c6002c67e420982be35120b0cd591aae08246a381611a9108260bb8d17042a087c0f5c15f1a8505de10481eb02f2338c0bb81ed199907ae67c817919ba334a0bcc1771992331c0d58165195d05de0b281e7196905960f584c7099205dc0bc84c502c913260c08c80898f11e464844c5964a31443798c4e896b381c0038e08895339040028e428943393c4b98e50890f3c3c1af8f10890b3dac1d28f6c89033e5c3238f9488ff3edc0ac8fb883df3efc0048fc083db079c65c81ef08f2064c64a41e783da11fc0c081e688ff11e464943939c6a0e4c719447b812e286c59742a7854e2ca223ccc8b016a3232238cde9063e37aa1d8c001076211c2239caa1151d11c61b8836888db1d1437286de88472cbc2118bf51361108e4d48b2e883b108c20e814488c32504401887487932ca433c845d16520f2422fc0a902891176594819b0799116e76d8edd06da27bc59741c78872071a22cc06b00da09f222ac07b00ee09f2228ca8f17d22a52227cb250ec224f43db444d87221612224ca471492050a21fc851164d049e59287bb024e09263e38146834f091c1248140819b2cac1ee81a70ada159406680a70289105e5af828088270adc0c48282881f0924042440d8b2e16640a2440b81b6037c0a04409965a0d7c1fd43fd965e26bc5f889b0824f2c943dd81270f6d0fe611983d687eb0c241898ba312250f464d58b2e879f190c2938636879b0adc15743c9854e0ab404583c7857205121e2caa306f60f521dfc9eb13e2051a1dcc23305bd0ede2928a8c876709f45ac8280874b1774595418b8b32062c2b443a38b32062c2b541cf96562cbc09d89ab06fa073a100c83f04022e240fd43a187222cb21a8c42906a10d163388344873f02240a242ef93320bba01ac03516550e7643e8bd110f50e6e32a846687330fd459643979ae636221cacdbf057a3702097c12f16510e0e4d98b2e866b2bec19a43819efe05547c0437f97320c22199c33906650db676d84a11db90dae214862e816b02d459243679d5a3b0a1b2cf1b02a63c721b0cfa106c10d8e4788b2886870d0c7d5436186863ea21afc50916590bde28f82f686b7250449e894b06662ca21acc635172e18aa1abc3570f790d563b8877906aa0d5e5e887be86ab1dc43bc87bc86a71d0c38243518c8618ba17bc66f05ed0d3e3aa8a0e8693220c4438b3c868f3d442cd8f52868b092c31b43439f4a055c7d3433b86762c921a0c8bd1176)) (q (ReplayFast.packedGroup 6 0x50a3a6ca4515a91d1601b8032823f047c08e85588e872c0433d84948e831f243e58b3c8e7f2cbc1be873d8e320f4239dcbd30705012e01a804b0065170e39185c286e70dcc27546f9828605c43fe86f889d70e342ce40a3814613ac59540a3944a2cba043c0a3010d18e631c86368e731f443e78b3c815b02b40a247378cde18da39ac881028d1cce1a38f568e630264381472f9e8a3d520d4c53d1aed059675d8ecf1dc9056e0b2815b03511cb6749872b9cce39f238ecd6d113635ba38dc7f5039b249c0e6422b9ada08ac6b747179db612c476e4713964e0514111803d0d9d1be60d886f88b1b16245d7858c8e233cdc7a247099202051a383c1eb043d1c166ca8d9c8e07063c13d47018c8a18da1dfcdbf12023702096cedb077e3b72094c12d02521642095c38302560f421e0c3c10776050237fc25904b6050237ec24d049e050237bce2306fa3892376c5950dd905a647986f682c733ac674816302d2051237dc57902851be60a187eb0af11bde47c8b3c8af73b4c7744087810e15ea37aca9b15422cf2376c59316751bae406881102851b8e6ce8db28dc31c2c2b8430d860e2e2418646df8ad22f5c2a346dd8c9218b236dc7250ae11b6638c89270f291b4648e86d08daf0aac5c082ac8dab1614245816f016a0cba295c25d0a551b4e48c86d1901e244a367cb2703fe2dec10241c783ae07640e346cd9046207c0a146cb86720c4a0dec5230a4205020d3c141034e06f2364ca450cda0d620dec183037a146a363c3d717520f6a362cb29057202a415546c38e2a1f143cc46c192321abe40d89128a57038c35745298a5214aa35fc18f0bb60dec2648bc30ac51af61b7859c8d770e3c2ce46b98c8a095431646b1965600ec35846b786e6167235ac5390a6e0502113cb270bb6063c0fd8b8703f9088e111822702891ace04c84668d632cac1bd85db07a91abe19c8321037e0c4a356c0af0d5702341b446a9964e0ca40c181fc8d4f1d642b846a5949629340a1469992e2282234acb2b143a13ac597437d86fa2caa349cee91dd60db47678eb11d75101e2038b2a8cc31654330858e8d1b19e40d0858484533cac78382288d033b8477946079d6e3b422ffceb71d9517f67478ea4896b398c73c44a1896a12822f9cdc51bb117c66e28dde8bdf12146d745e99b3236ba2f2cd991b69085e10b8d8882bf057c6b245e39a9a359227fc15f1abd12a66a68d5e872708942ff8ee2844b08342fe8ecc841b08342f98eb8841b07842f88ea683c3078427f8e9083c307842548e7a83c30e4c0f0820d044a38aa1c9c3931cc907862f081e10bde37c22f0c5dd0bd2376a2eec5030bca371a281c4850bc636c2242c4850bc2366a242c2170bba362a10bc20b042e35d2105c15f041635820afc1f302be353a042c14b01b6023c12d80848903223c11c850286a72654385814b115e1c941a9447f961e27d205cc681017105b6352816c80bf1a9402f416582ca181a0d4c16519b206a42428cf083e705940f9847f19b50e061c08480898b131424046038702180a345c4c50c051a267a78f5c8d0f3d347ae46859e9e3d6a341cf4d1eb519fe7988f408cfb3cc479f46779dfe08ba339ced91ddd19ae76b8eee8ccb3b6477646639dae3bb232ecead1d89196e7578ec48caf3a1474d46539d0e3a72328c21d1cdd06ce6f281b28c9f379c0d9464b9b7a3742323cdbb1ba118d66de8dd28c2336446d2400b80163602304c00b1afd181e66c81f282cb181c0b28cb08c0f32b466241ef9f5e07ba10fcfad03dd08567d78fb283d73eb47d9417782ee35a20edc1771acd002e0bb800b1ad505e60ed8d5082ef181c0f5821f042a05e40bb8d188c0f076c6aa460583b6354a0f7cfb103dd0d0e7d1834289033e4c24046039f221202299cf8f0a6518067c6853287033da41c044c59ece0e02243cf63098911e67b08478845f3c34117422d9e1608b21b2cf0906ca121c78a436586ca3c822ffcec90bfb3ad42f9cea30be33a3427fce7709530e4c730421d9c62087210cce2f0431084e7168212894338a41064393844a12842548e27072638da254c4a91c8912862508e52836737dc0d941f59bea07d20f4cdf303d112d66f781e0844b17bc11284b51bda13fc6fe44b5896a382a2f7cdd70bd3370c2f2cdad0bc7365c2f0cd870bbb35c410bcd5d0417057c6a541f399de06a20afc48502be085c1058d1119da07ca0afc15f1a79121666b847f995a33020c0cc41030108c661f818083df08c40f7847f1f7907be0f78fc4846308c4242847f1f7512160f78fc287030e047be84851ee50e061c08f86898b13147bd84851ee113161c08f8488f311e47bc84851edd11e61c08f82845f08bc2438f18845f0d94792422d845a121c78b422d86ca3c8a114c229090e3c4a114c3651e3d087610e8229072638fa114c4a91c9908762508e5a8433086410e83931c7908762548e4a8433128472c4213842608641c98e3a843312a472442138942395a106c20d04260e4c71c42138952391a106c4a11ca906ce0d9820d09fe3812106c4b51c2507d611781f509fe380a0fac4b51c2107a611681e909fe38020f4c4b51c1d078611481e109fe37fa0f0c4b51c19076e0ed821d02f2345410941db82be35020d4c1a9043208340fa8d128353057c69f418183d211e40c081e10352076c26241df949a) (q (ReplayFast.packedGroup 6 0x3e746ad853d09520e5c2f485f3094206a407486ed05b506a676d8b2d1656143473a8e5f08e2365426288c51b1e36840bc845903e6178c0d48d8d1b3a36e427d8de103ea08647358e811d2e1edc308864b0366194432b88bf1d423aac32d8db31b9237740f482131cce39f47498ea91d82199433b84b50bfa3af476a8ee91df608b43ef867f1ebe0d7c225841108f63b1a252c7cd164911d644d80e5177a22fc2328a0f06be2cb4505897316561a5c18a84750f6a129425684030a1e0fea36bc6d71651226e305861f113601e603b807b04fd01c6038807904fd231e3cc8bcf0f351cd64428734913718545de88bf08ca283c44d806b165a2c941af8a2f07221232461c81b123a1a04489489b8c3e182c13f806d1185112e5958eb11d660dec225889b0ba6054a462c53d1af5230e5de88bf08ca2cb4507835f0c2a11ec1c8848c88f728bc59244658c1611ec50d8465093e2cba44dcb2b12e60f743c68b2c88cb1a5450d8b2f08ca0dec5954689803e00641e380a9019d1a0645988b1028511663d68b2488ab22fc5058a1b1135105620a835f0c3e182c22a84590c2a2cb45928a2f0722123220ac415177a22fc5078a1b08522cba20ac749164910465968e75096a3a547548ebb1d9e3b9477b83650fc23cf434482290d0217fc2fe8e891d16104420a8b3a91831a0411446899e721a2245fc98508522cba44dc429165d18b63168bbb0c65225650d8a1291232c9c1028b53040522362cc819b0b19222e42e814312de282243dc1c503920502065c0cb028921de206887184f601cc140486f965236a42858db31b9121b61bb822290d728445ed8a088e7b2b9c39e48698e7a2cba004c94900110f1e15b83c690cf10c4432c6490c6d218e440880110f9169e337824b0b4d21764c5898f028510d621a836f075213aa27dcdcf09f636a46d943cf885219c41e74307861e2dac183485b965a06745d6839886af0d5c59248598716109c35b48578282102c019481190221b940b948559302214e50d8a0a90a3204420741ff964e0c840ff484f96560f645d383d687f312bc16d423f9656172c1fc423b847608fc59d452589ca2cea062c0c50a4a0512426c695141d21263ef8f3a8227044c088827a88d72e9c235484783421632421c715028d210645a883f96022b52247c491175a123a41dcb2f08de2d6c234437986f2051241cc695141520ce11983d89063246c38c8794905f000c2558144905b08cc1fd4823808607f21fccb2b075a0fe240fc19f0b0920760c3827a902b0ca413d469994121a64407c96f0681202e1778ad48db71d6c36d42419ada35bc11c8241028909263e28248813f07f404f81fe901309ec052827e900f2cac1ba83dc900b05bc2c4417f82fe065428d46bd884e0e3c35e40d181a20512369c93d0da5165e2cb87fb86ee158a3f5cb27031e1fa601d87e7839207f23f2c6450e6d1ec659780990f6219545db84668eff2cbc214864908cd12e634a835f097228423bdc151028d1dde5978ae70e7d1cee597873b0b3d13162898776846308c426246778ef619da114c77f0ef608a223cc23108f10d963bd83648c0b144c30244a18dee1282109c6f70425177628981810bba377a10cc6f70431194637b865083b7144c0ed41798a2605e20afc1810a26057a0bbc51302ed08360c086f70a26083476545ef8a2606042f745038a260604281422583021bdc289822483c3060428986f703c23a9227fc1810a2613fa2f0c513030217823f1c1810a2617746ec42178a26060410b420b8a26060410541f38a2606040f9415b8a2606040ad44858a2606042428db48c23002c308468b84621a2a1c0c2310701180e1188602890f08c4243467f8efe19fa33ec77f0cf908b63bd822c845f1dec780822e8fc31dfc79647df8efe3cba3eec1a10a3516e62dc83a515211f6e3ad89991411074e48d87c080a707f4029820283a307440e981408fb3051420683770acd1f5e0d182ae8fab0c3c5b983108fa7075c0ec81408fa30e546e647cf95322a7459e4127964a045c37781268f870d7c5178b2d0722122a0a9c78d02a62cea3e0c93d104a244a3dfc9871312050a3dec7b5018e0512113cb2700860ca4113473d94361cf23ddcb2b00721b1a3dcc1f112820ab23dbcdbf05ae37023dac4a5095a2cea3d9cb2b080a00fc1ed47b1965e026432a84648b5b0c6c2d647af838a07b23d6cceb0f9a33a20b2cb2f1d660db40b247a9927a21fa3d3c96314cd1e7e19c830e8f3b3d443b58f528f270604289820b0a7a0e5a3c7ca1b0ea6282a3c6c40108062cea3c5c233070e0fea231c37d08c602741e8409b8132026c1e84789831e1e22398c6550e611e2602185db040d1e1e73a8b2d1d2e3a642868e7d0e673974733468984623d2c39986890c06121c3bcc3430c020d843bc47858c8a09441d9460986be0fc2005c5130c121e146ad87810eee002a3c2c1db00151e061158d468eff3c9c29d8f288a2734340c88d0e8463144c59641818efe060437482308eff2c9c5958231008e06023bdcf0501463c0a3bccfb503dd1dde0bc81768eeb1d6c39185708ee7072c3b8c5eb0b8d1dbe29e8d488edb0e442f585848e8b07243a24035809a00d4019476b94de29b40a34769828605c43ae476786be28bc24a475d8ebe1bc40b9475980ae2cb23abc39109fa12523a8c75b0ebe) (ReplayFast.packedGroup 6 0x4141ea499f964e010c0c2499d96560f5402186d3164d266e32280db01be06f459282fb060a0b94393862d1336264c593818711f209ea4cdc40b16562cb416484410a4213aa4c9c5db165526465d983d2931f0d7c517848c830b2c9c0c2898b8bb607f24c3c6b50c6d25f659583a90c2925ee2828544811302242c4417d832a05f428d49799656176c1e945ab831e16aa4bbc3b9165525b67ce867b1f3d13ee6dc84fa92d705bc33d858c8fa30944325477d965e25d450d859084a7360c1298d848a8f2ca46d58db70fa105ce2a3877d02e518c6318862a909f0104202884e92cf21247a449618be61282374cb2b028a00fc11f442b86f62582023c6e9008e2c9a042c0af085602124b0c6430ad9257e0a0840b04c60f324aec5ff1181256e2498b670929158e1bd85628fcf13a43f341f383e615062a08b2492b3367c6d988fe92af05842d749558e963a024a9c0af091518c65e2863092a3229c4548142859b08cc166878c83e707cc0ad87ad19a9253e23884fd0849167e04e80990b3d207e35a8391103d2536415857892970df41bd873c928f013c01783d88fcf2cbc1bd87b08f6b135c3da4037964e00dc3f3477b895627ac3bd437986f20a5c0a2840d074d1076744841d1d1525160f48dc91bb924fe3148621061124d62458bb7091924be593809f02fe00ec0a043f78a3e0fda3fdcb270632063c2e68053040621c4055840d0ff6051239ec73d165d24b6233807708dd05ee0d0817a83d31d8c0f444a18ec612820fac76303e9193e3b1864e83671d8c0d941e18ec60782492cad70e811dee3bd81449243209449e8878812b0e4426580950b0918fe31f81589223098c317442d885a2614597483f931a20fa486c06700d2122a037c49500de122a212c4d9084a1352365c3190d95242e0c783190dfa024413d49098e8e246c489444b9492112a483c18d0b3215aa382cdcd09f6142c38240038e2e04b4001840c92071914336843b04a218da2d5c65504f516a62d485ab028924061d28a550a76159244ecd6d113a35ba47fc3951b91210e320815881f3210c597405f80be03e2002c005028d23ee39a87f9034923e645586d291e702542c748f1814e15b2421c84305151f1659789d30f8923be07680f1101a1fc440188da91db0aec15a8b3a91d7064449088830359238e4b888e2836b22bc0da48e98bd611b2473c8ad115e050a2c0c7f511ea22042c0452589da1492472c8030af1238e3af878891c317ec2d88a92857f17e415f46c38f362f3c36147639bd60cb46f441778ec605dc46f8d6282ef05dc6bd48df9ada35bc5c88d5a91bb3a8474f842d130a2cba46dc6a50df52366024802f04090afe33782be91af29141a08ad491ab1c342b848d38026003c35a866f03421622067c145078e025c038c07100f2055c06748cf952a2f9c54648cd82ea17e41c8837f9786161a115cd490bc62c9c6bb8d790456356c254430b86fe0c2a464cb2f143a1642429c16110a5231659381890472080a39bc73705de2822365c2450d951abe49d87470d5d226e3a3891290b33b9477385091d8e17fa428c31b08160c223efc7df06be2ee443547f3964e22043fb85768de71bcc59247e1964a24d43e485688fbf10b44c08b2e8f8b259439d47b589ba2cea3cdc7150f8a1e6a3cbc28116be0a0a3c4c98d145e2822169cdbf05a637023b2c96f12e204c2325c6450c5918d632586351b7e37046db8dab174236a233fc971151d19de0c385c8845f19dc33f4213845e19fa0f4c1e90425076e0ed8d7a8ec705dc6be467f8fbe19fa10ec7df1e79086610c86f7043a39c23acc2191cd91d2e10c8e6a88e303cc23841ad8dd206b23a2c74b164917ee2fd8b2c8e6f1d94592432d865a24bc59347278ec62c9223dc44908f511d600a84748db7152c2a688768a530ef40a0852910b1074e3a381d28d9314ec364442f89fa0d7c2798b2486e70eec21783728d672cbc32a86b280132aa40044127821e049a363c3290f111ade59683910bf61612295c6a10a551a9e454870f0d4d0da621588b506d202bc5944369916a2ca404883688d1314841c786b6886b14dc21a467d8de2214232dc98f0db5187e06f874484b7096c079843d079910e62908439071e0ec230ac6c71655178e30285e285eb1c3439382f489e7286c3a48a0e89e325c44b78142898b175c2e98b3a894b1d5449c88b50da108b677d822c8907015c019447b828605c440188a1089511d635a84ea85c325e4170447181ea0502232c6e907a9112e3f98578882b1e341ee441195e615ca170c1b105c10d9612e8736863f094417142e195ce0b82171c31b04fd0b86452883e85b71a8443542738a5a14bc0a04269863209fa0d7c6770cf9034e20a80d3031e2c9a0d4c20b042e0e5c1158d5a82db10a4758416b94362cba0abc06b00da09fa09bcee501d31f8477b836481cb29a47a940d38d3e2ef423284751136039420a826904e618847c586150c16187c34b82e7063e0c6c18a82e305c2375440988bf1416283c4b98d831de203a425287970dd2034c2ca82da81a712945968b2b00321e3436380d31676174c42784f109e605b40b540e9997e2cac1af8b2d12e6063c0c38cab03221a240678da901d22c945188a2904c6120c3ac82df00661e3437481af02ae1e5c2ba81370de903a66ca818f1a8e11640f984710f6e)))) (q (q (ReplayFast.packedGroup 6 0x26b6254839684ab095412b8140935701b403d848e80672cac1d780329147228c3ba49a99db63b743b184af094e08ea4d3c3ff074d09fe45986dc84fb09f45bc827e934b0e5c6cf490192022a421a5c34b0289268e12285cc93430e5c2f4445f852e117a3bdcedb1dba1c5c3bd499d88f2266e2998360911f19c4447477b93e21dea4c9c71513e20ff24bec99b055525b62f4896092c73a4c2778eba92872c9c18c81bf11210d2e596838507fe0b7a187c30f112202ec1a5493390de09ca0bfcd9f02fd21be59383190fd5067e4248f8b033d1fa63f48b2682ff36a44378db302fd117e24a8491070a117a498cddd03d124561cb8d9f1b650a161e3828487c72cac0f1818907c60f62487cb2b008210141ec419f9e923d5c243819e912f225c595405d8de601722cec38b0b390d7659583ab06b9210e037823286570cac42148dd8f6a1352396c72d09dd225e1ee8b5307b5223e139870090b319140c785db04e615922acc55909411a9e2ed826e81fb3d4407e8f528a833af476788590a823b92071c43b09be038c26a42c185820ab22f0c7250d4d170e2868e5c896b12d42f045c19142228c0a145bb9656137c1ea45098262170a0c0c181044a3b1c28488c08b6316ec2d885bf0b8216f43b88b2c906b13c442a41ad83220d240d647c186821f022d9c6e70f8e16ca357c8b50d5d20be45b8823900615e23f9cb2710262a7c3f947e3967a1e56498823e84eb10ec13a47939272244a3bcc93312861bd221fcb27110a1b9c21f46f79ab61bda396ce75165a2cac72f850d0e59112e410880308951dae50d87948def13fc37b4513870214cc28947638e2e0514383cedb09563b7237bc3970ede06a2374cedb1dba1c5c417812c8dbb1c342e146db92ca092235ec7c501f1197e4478897028d197612481270dde2f5c2b4464d89e20d665178a12824b10ec1ac41238246049443c463988621b72114c18f045104a609d8129028d0f8e11983e300dd184632f8638862f0c5c198830e8c033b6c2538edc87d7258c4344033965600ec01983eb07b117f646081810a830db4758451386860d8438343938c020d82129c975145e13ca114c65915c615920d4c2530a8206a20c0c8dd0a82094c3b182290dee060428983931de517be12985410f25178646e85fc8bbb150412985dc8b93237432e436791ba0d9a0afc54102bd083646e854104a61d8c10645a98a82094c2f745038a82094c281422591ba094c2a08763044913fe2a084fe8ab3150412985e08a53150412987e2842f1504129821684171504105415b8a82056a1cbc253072d121612985410909145e12986108017094c0058d911b4d0d0e4b6834286c325b41b044ef91ba3aa2267c2531b1d10561298d8c877b2374755438f831e19142b7435d8f6a105216bca1b0eaa282a137c18f0c8a159211fc7551225078612988dd0a8239d40f0419f92da180c3bc4195872a36a207fcb2703122244055828081fb16a40a7876a81130d6412a826280fb0c1417d80ff047e1c9c18082e5060a0bec06f8089165a03fc07e819512de25c41a08981033e09bc595896f12e225cc592814d0fba146c2788b2900fa1c8c27786a704f509be06f8b2d01fa2cac4b983910816098c000423f8cda2cbc21486490c6d06860038b3a833f037c59680fd165625cc1c881870816098c000419592e609ac316866d029a18ac4b8896f09e210b42148b2b165e01f42af851a80fb0e44592816f032a06840cf84cf00fa2ca43408723104a13bc1b186a70506190431d82cf05ae08cc11f86f303560b7c27b850e847f21d42ac85fb081105fe6e58d950bd103f607f80e305f60c1439380fd0cda115431540fd8cda02245228b2d01fa03fc07180df01b60c14180872702fe243c45a8b29047e17ac1c8868d077908fe3b883a5152e2154597823f0a5105fe0bf8b2a847f068435b417f81fa0c0418280ff165a0eb43b885d1164e2c94393891d0f8103f604482fb01be0c1407f872706020b9407180db165a03f4135840b16560b2435e8855165d041654f881b151d03f607e81051036060c593410580fa04145478a9f03062c9a07ec82501fa11445488a450bf618b42a984ca820b0e445fd866d0b0a17ec4128a9081fb03f459540ff81be036c0de40fd874a2a7c4118b268113041c044409980f6263a044c0db01be06f417d83050c960264082808901fe036c06f81bd164a0bec17283010e4e2cac4cf87b110362cac0a6809d030e26042e4851b0fba05bc0ca84cf16522cb445a87750f8213c40498835047e08cc0bf8a8e8113026408280ff01b6037c0de80fd164a0bec17882e50e4e102c1c78b2b165a0b244be87b307aa10042eb89930db6024c119818d0ace09bc326866d01120d74287858e82ff0e941e94099933a1c9c18082e5060a0bec06f8b2501b606f408280e30c9602740a680930cee061c0bf80990a361f74597893d104a05bc5948981116a2cac3ba87c106ee267c59684f1122a1ba40ae8a31145220d428b8a8e933b102c1b88b2a8a2f145c37a8ad915a920d62788a4f03621da4378883510fd041606d80df037a0bec18281050c96036c06f81bd164a0bec17283010e4e2cac1b8840b133e061c3ee8b29116a24743e045f18be207a24c9c8ab133a264c47c8b26933705bc43a410593362cb459589a1176604141e949a19336) (ReplayFast.packedGroup 6 0x2840f1479585760ad41ae434f95c617ec16b8a1b0eaa25c44b7834f11ae0d045168a2715f2271c46a8825025e1f3c48b87948bbb177459645e1813a232219fc331067d17762ee85bd164e17dc2f3851f0bc22cac1d58445063219bc3878471061607242ed8b2b0166094423884e1061a18ec198835c8bc32ca4019812515c629145928b0115aa22dc45c864c8bbb00cc1298b24894f24f441285e11212229c32641e383c60a0a092c4a70a3e16f409244a78066094c592423b8962129c11d45bd8b7a23ba1f0cd951b3a17941f045a79daa3ba211ecd6d047a35ba1b0cf5506c1107e28f86450b4d0b366ca850312c2065429442cb91da107c2ee4119859a0b2c3c6410b80c21ad207cc119021603e2485c9b51ad923be350803304a62c92387c1c50e1d20fe43d829c903f2c043a6465f9ada197c6b744eb8eca20fa222c44509d51426009800f103d040e08180eb0a111abe00a800d121519de48e86ae8ca3042445b88ee8c9f148c12686768433193c10c41b3836608622e4c64f0ca10d0e0d98650842b0d0c10a41eb868607aa1dec3bd0b9123861de8ec0899f0ef475f41db83b6133a0bbc177099d07d66f181f4882b35e420a488f8496223a450c3ab129d213e37f895e8ed313c43b446f991ce1be2387c24713711a264278b2a89bb147c26e465d8ec223e223ac01108e915064c1870e8167177c059444b9142112a290c3a511c10dce2908372884f109c344417f8cba05fa0b2c54102c925660e489b68be7114c44b44a18be61282489c08d04f51b2e0df86ca8a5314a425042af913e244a036c2a700da0aba3dacdc90be119763da89588bbb26bc1e34117964a045c32e41e98bba07a2497ca2f141d240e2098649019d1c0e322870290670e5c2f245f38b520e542f94513890e11e428941e383c620ca326ca1b0e921932392c72506ad13e630081a109f108ae115841481c71a8407148ff964e0c840e2899e8f2720943c947b58f6a3722421c391108523163778568914714dc29c887b0af121de0e282628a6702d43e14361870211e41a18533042a0d840f748078466138a3f5c97112de11ea11dc23b02891f5621d86308f6b142c6d5457d8afa12823d5c87b06111b160208978807700ec1ec46bb91fe2ca2347c21d1e91038e27e83ab01c515f64d085f2896b397c5958b2d1cea143425a4579881607b226ec6a112050f8e73e84ee87c305fc1ca8dc88773188c306827a871f147c3e8434d9db63b741a5c4a7095e2cea195cb270086262a092c66d02490bc612885390a6e26ca0fccb270bb61fa205ccde103e900ce01985f9165902ce34784dd0655020628f80b8806717ec593834d026a02cc4128239165a00cc2178080817310341c7408181022cb41c88973164e04d433681c9038a098c4d886bb12a602e45944081964e2cb41c881350cda020429b80b91652254c43d40b992e225bc4b98825164e24e43408b2d165617ec18c8251039221ec131814b07c611ec0a18b25100611843798b2d091601bc16f80b500c208cc0fc8282806717ec593834d026a02cc4128239069625cc596803312de25c43408939165a0e444b98825164e04d43368b2b0bf60c643aa842f01720bc43408b2b0fd20644592827f089223940a142f184c60534278827f164902e6596848b00de02d446a8143100621d443e86f3118a0ee2019cb271652092c4dc890f072219b45958319085e254c05c892f0066007c17883c8869717ec593834d026a02cc41282390afe25cc3368b2d07c225c44b7853b12e620942fd89390d0215e4401894d10ea21f40c886f3164e2cb448785390afa19b459583190fd22314131842f00de0d2a2bcc4f104fe2c921f0cb2904961b1429b85390afa19b45958b27063210bc4a9814100760f6404f8232869b2cac2ed8b268197016c065430f9aee1052137c3e107a908e65488bfb1519060e11c820081731ad44dc80b8825f11240b88a9281c307140bd40b787fe201a059cb2d085e0e445958b270cda02dc0e481c504c6122c05c80af165219b4596842f07222c9c05b81c50392098c2458b2b01720184057890d0296125441482510bee179c18c85fb025e1a841d5830d09aa176c09a83e30d922a344b8896f08f60a0c07080b30f6904be5968b27016e07140e48263105217e42fd812f1656176c593412f826a060c5228a8d152604bc59241838cda147c32285a481730b244d840b784a219b4596842f07222c9c18c8b2b016e2ca44a980b90d420eac18480f50d6a26e44d840b9965a0e44217866d016e2ca44a98b2701722c9c2ed8b2a8173094418c8b2b143609bc4b9851f13721fac4d840b7965a17e421785f7165602dc50d826f1376147c5938b2d12e6243c4b78971026a2c940c18251063202e2137c5af164904d628f826e825f2b8c3b28ad514f225042798a290dba1454278880308c215e443e87ab026a04ba0c1c47b0e32228a05cc18f0c8a21dc1c740b784a219b41c88b27063210ec35083ab0faa122c0378309053e243407a80b7136202e40c1834d061d26ee59385db165526e60c187dc86d719241b549b781ea00ca4dac4811add26ce238830892a7110c4a9492f96562c9c4d88011007624bc419470f8e1e228a4d8c26308ea0502277ce9309dd07fe02181fe9073024c11943e187c20f4a2ddc5bb10720f524d7c41911d9)) (q (ReplayFast.packedGroup 6 0x484415848289c3176c322886f09561382447c3050e4e0bec593893d00b603d407988d90cee2ca421d888e91b30bec182864a80b7206c48e823f0c9626bc42a405591b20ba402d8054815b21c405649af917a22ec27847dd830e1f724d6cb2b06f61b12375c6eb104512fe25f86950b5d1f9e3f38b2e933f04ac1c189e9028d26662f5853109951f6e139814104c616761b8859c852b19b414a44d389a62c9a235c0df007211aa104c99713320bbc104867e8cd31a5c3344325951e1f6c0d84159864a05620b9c6f102e524be321851f0c5d0aae05a872905552496337851f11191e2e3c5814483db21ec0f6433383a20cca426c4d91099242e074836d1dc9047e394811e820f041c65f49018a4e1a7c3e848ef808e2caa398c3290e61012e02581409157286c3868900914f0e4434645ef9652007c00c8245079113060f984c0835317bc0d48b268ac70e442b147e5920e2ea40c645cd8bf617ac46743bf872a0efc59443578c8a09442e6432d964a1d24517835686130cb448d8308819f104c06741db83b635b40bb81791a92351c5c78d6e81ef1d1407b464d92ea1932098c0ed0261085e12587e482ff085c0bf446b802211aa20dc2170835207e4c6881e83a722ac0e940dd8a9603723ffc8ef16591dd63a3890a8aff1ffc596411b913e15fa07cc11b01f1098629c82610fb900061d480008dc3110c13380db010d1ae64cc87748d53229c1154659803a006412045638cf21232269c0430d51105e4cc86e0836f19645738417165e2f0c2b140ad8ad602b410140c196560eac596402d818200b40db404f87f6013c1f8438b831e0e2a1ddcb2b008224921c5c5db099104c60988822868b0d1450183bb125e2c945968b2b099a134c1c58471029a1ae43ba84f0868b2ca449784cd09a619141a2438b87160ec2017c02f05d124be07a80f30379249620286148fdb1fb459647fd95ba24923f6c84307220fea37bc5fb1525130637b892e8777027426684c107761fb459543bb8e1a1ff459684cd09e22cac0a6847106e20eea3fec0f301ea06f23f6cb2f06f60e6a222c7fd0fda111202ac0550409262e2c78b850b15033e18c8689019d02b602980ac8d672cbc1bd86b292f7092c476828092f32a7c59380431655257e5228104819724b4065846e80030e340004959875a2cb24abc2330232254e04b827c8827091418c8412929f0c3c29e822a925f356c5938d470a7a26b2479c8f30b0924464ed89df1679211e33788468d8b2cac20286c48eeb22e43ba442192220512163c14506ee0b1a20dc17f12610e7e77380e88597016c1cf42b7856e0ae4165841b08420512039c09700e609f2257c98109e5126e24d83850ecd08ee257823a8e7b2cbc4c0873c84232b943528ad4819b24b4066420f8422083c1f8483f97660fca1b7c36f0592167241dc40b061a099c40a406b80ee01ac248448389e2255a235c1d1090501ce597807b08d601ca382cd9d0a8e36e43824815864220fa3ccc71914361e62039c07b00e611a224bc749125d070e37981c2890b19e424b43b781da0eda0cac4fd00df0e44037417f83e618146b1830f1b3e12140bf81948ee72a7c547435d93ce0d2c4f7835c89f313e476d45299b5614a21f0c08d10290906120853d164d0e5e14b883a83d30be456a419583e618146b1830f09520e5c1f08d950a0607a40ca85f08ba317443b941d583aa0eb4595462f8cde18ba488c40d070e163a0c6c18d0b32159a038c79f00e1242e49e86d0902b063c40a48c9930a260446448f1830e0eca2fac4b50bfd0d664ba835883ab075429385f50d3e171c2e58b2a8a9b23c42b240dd8a9a03741d94839831a20e2157c93b055d242649d88b51135240612488c691df0ffc47742d186ce198a08cc3ff080a0b4408c48ef870a0fea038c3c700e2051244dc91d1135059e1e3816711d90e6602883988e5f0d1c7aa42d59e860d1c39742d185aa0b440a240958cda0252072c0e51ea101c6049807091ab19b43b648c9849619c431746698cd225ea153cb290cde068c15347d7965219bc3eb48a78bc614f418748418ce22442284c66d0a1106660cc85990b191e7e15b879e8fff0144202885a8f3f06341d9479589fa13523b1cdc903e90ede3ff87ed11b5064e4bf898303260eda389c01b00320074389471f9d2e0ef22fec9610a160b32106c20d0bf91c3e28f866d0c5d07fe0ff8b268df7240454643bb87761672366c3bf0f6e242a27ccedd095e13e201dcb2b075e00ea178c6a106320bc2096c12d1dc90f8e5968e750a1a0f8a2bfc939104a15fa2eeca951522209c0d84363964e1d8c4d4803d03f5085638f836283df08540f7457f923608fa270c67104c618da255c26102f5045e1258866821f043c08b423b895608ea253c7591d0102862d880a0888b1b3437d435d800e2cf210fc64908520d120f5c1eb043d0d3e338895284d31c341e840898cda02241354123964a048c462425f8de211220f1c15b0951049674b84ce821706fc3cf40a1824a29142ee8b2d164e2cac2ed85e70bee00cc1a78ae310822ca433780b304a21e54050857f0c1e0aac59284a712b2042c13440a1965a049452285dd164e2cac2ed803315c621041a785bd164a2cac1d58445165217dc2f380b30f2a0944337895906321c3c270814108e2129c31d835d06621174189825f00c2) (q (ReplayFast.packedGroup 6 0x2cb41158d471a920c840b583a9034e35240ea8d49075625cc1118d49046e18140ad8cd2846f221428f853e84472ca43aa8b250cfa16a20eac1d507560adc6d182210b921c1408d8d9483ab2ca411181db1ab6147c29f41a79baa0d0c1898221046e1bfc669815b0c0a22140df83390622036c0bd416b9a9216fc30281770016069c11f816b165a075211fc8851b4618d42e485470e0a365444f8d49123224e411f431382ee18140ad8cd2856f206c0bb860502b6111420785a919a9088e6d182210a8e1722110c00b1b4618d20b5c1a71a9205ac11181a702d635242df860502ee002c15b81a7044205aa15bcd95072a368431a85c91b9a36dc2528daa8447129459442219a921974592416b834e16fc302817704422ca46d482370b92351c0df8b2d0c0a05dc08d8d951b4236dc6e687b705a608cc0b5891d1a9105ae0b583a5056e138a0b5cd4902360b4c3db8223165e094449c881b0eaa08fc45888b309e2147c548887310220e640b0835f05b62824509863902d50ade43686c6844709443988d468443069c19c8b2d00b6351c0df832104ba0c4c34886970a56352440d8221164a18ec3b085a88443068c59685f90cde0a9c3eb819700da02d415b839906be2c9422786f3035608841c38222834f16fc30281770016351c1908d49165a08ac6ea8343046e18d46d18885048a06fc19c831101b6068c35a88d9034d18ee5928d491a8e1d74425853f0a7619fa2d4c7750b5222c44b7845510a604c2207c15b19aa1bc44b8840e8bfb06c40a145bf82b6334a281c8bb106908ae1d785030456140c302817700160ebc0068dd508d6356c6b1894f1b4618d42e487050a8e046c6ca422b868618140bb800b001a18d46d1822b08d62212281c15b19a508de6d48b290016191c31a850b1b2a368211ac9a9046a08dc1a642d98c760b64140432786320c9a1f0c50307c115162fd85bf152114a6125879e87c317f42944255802a003412a83e08a2319d42a2401f803e006418d83c7012609142884397965e10a41cb444d8cda1132488c43b05290f3e34f83ce91fb191428f824b0c5d050e0a187ef0dd51ace324869f0a6218da098cb2f09d21aca01bc27102622c9c0c883210bb600da2b2c3710ac90b16594894110060b1246cc38d057d2356322870e90b300541b88858917322e436e45f1944e17c21cdcb2f01220e6a44dc5310d3e224a392c7251649226629888d48337066c2cc858882f71bfc0bd8140912b22ec49e889a9127094425942b38bf61bcc0e0427190060b0a057c0af04e20aca15ec8fd057a2ca2447cedb13ce3b72259c429096506965938a9f0349170e73a8b2d0ca6195c2e1874a83bb07740fd41c1965a13f40e0442383621142114cb2f084616441be82288ebb209c4b8875c910b356c29e88448f571c1405c463f86321eaa060c973018221522dbc8b1129902965938189014a0a02260c3410ee90fc626085e881332ca405480990559030e06181448437245c48f8b3c81ef005c008853704d500ae01583f080bf25cc1d285b708a1017630480270436017402f80f68bbf0c8c34885df0c7d2196322851f0c65194e3298e751d0112a60f984a88d771aec49840c792ea2252061c0c3018e1252422cd63061d1a7629d8531151d11160ad874919a90dd607680f1021222ec22242758d3a09d2010c985087616ba00ec021003a0dd236bc6d712f9171634f825d03ae07642e285d89063147c1b2450986620cf459d43518bf2142213fc66d0a3e0d4208fc3ad04fd03be0778b2512821da4517811e8be725cc22b85f28b0722142c1482b9b6e37323c3c4490ee51df6324825108521c3a3b8c93712922cf22c0c8010b011cde260896c87e3009c1f847279ada35bc449889916791c2e27b849912b515666ca83950ab11b7e38586b88d1313a459786951302283a0aec15d143625c40b08a0e885b10b421484f3165d117e344845e86eb0a5c1ba89a68ce7260433946778a0a2cea339ca1b141d17c650b8a0e8b5725cc1d68238896719b4432447993061b72052c0a50156080a172ce750eb23a04329878706ce133c7698673035e1a0c774822d10923d247ab8487070207ac4cd84791eaa3d1479b80e91dca0b9476741a19db63b7425981a1122108fe40d823e87332cb411985f907321e2a2d4c93b11850f8e54e891f143e2b742b9432b954e2a6454942e59cce0b92182c5a9072a17c2180c6df16490bee1ba889685cb0f8c75d405b80b6147a0c2c18f00a501a659385db178a1abc49940679036226a031cb27031e0caa02dcb2500b625cc182872716562cb41d5830105f60b9442a8b2f00c625cc1d58677165219e43ee82c90cfa1dd4034806711761f0c39b4063964e0614164806303a616aa182c2fb060a192a2b7c6430529016e02d8b2f0caa15ba13fc5cb0ee10616593818502f60104594811b04fd15be02d8b2f060a0bec214829489c30e942e58a92899b190c21486710c6d0abe4c68496808f011c42281fc84ff176c1bd85ab0caa063c04b840d0add04864ea877c80fb172c2d885c680b72c9417d805b060a1334336870080b70c14447807d05f61c9c1728a1b165a0484182888f06020bec3938b2b127a016c2704121965224ec02d81210c8a063c325827b10aa2604031897104fe2cac24185db10de05343ed41219436246c41882af0a82) (ReplayFast.packedGroup 6 0x1e3a0bac849164a090c4c086a10a822cb4336817502de229415484f1143616ba1e6cb2d06a209441e680df01b615bc59543cd907e16b2057c1a30cda110c05783cc909321242218441165a0d440ea8b2a9093094446a4243965a0d441218b2a8f033d7c243415f82be2caa121cb2f086a090a1efc40109ca0f7a375c8e30361104650c89290821119e7998f43068e1baa1d1c5db0745090e2228b2f0486119a3a7c39303dd067e32e8ecf035e19ac0cf415f807e10141e9415b82b61e040af419f8d0608b40cf46eb8d8a067a345c3470d891a1679b868a843b087434246c590921a12345c8491e9519ae76a8eea8cbb3b4c33546359da63baa2f1c5e30c69002e00586348c073e2c34545c19f16180a1c9cf8b0725166604e85708107166421580830b1914ae32e8b2e882f22943624215842a2ca2077c74f082d03ae07580ed01dd147607881090dd5047e28e811e836f2b940db43b782120eda0d4c30f0351148e291852a888b0034222430f83e61702142c0930496191414241998bf206620afc15f061d212e1d283d68e730d9c33245d98a6e23622d0c5db0bb10bee48285a083732cac26c82fa81cb039424281b90e711c764778574800b1c7444e8004907f2cb4115883e8d273b1c349442589fa0eac21246938d2609a476946539d8e19ac3318ed306da3ac4149426984d2194a41fc11b165120ae04a884282fb03942428b3c825b14e40be40e9825a03a2247c64510560b1a1e0c0a9093e123a1b2c6a106c9012e1e0804a8997147c2654427884e0502415c645120d205e4b98a8e883b0254119401b9b820af46df40198032006c20e48119cbe0a4a002c005048105960b280e8901b2cbc759836d12b91ce67a88f5301ca1e745358738842b23dc10a4609965a0d7c41f86088fbb191414a43658a3e0d923a5c8330bf918e66b1874a802f36ac31c8b28802b10a400b852d00291f6e4d2868886cb10c432183648faf13bc3294199833210823dcc8fd0a951b16572881e8cbb0dec321892c81a32cac2ed8b2f0c860dec362892d01a1119e0ea808f965e13a40478466896f3b6c25b8edc8527399c1494639934a1972115c67904550a4e31c829288df2cbc1bd864308dd119e597837b0c86119a3b6c05b1ba91cc648784bd0d8917162fd85eb0b891a8e4c08ad48afb2ca46d583950af919766d985fd872a25122ecc37b07bd0ab60f889390559130e4b9835f098628222e2c825151912f64b98695097a282a2a5c2231b2a1c12249ce670bf912362468bbb0925149e13387d289b7098c14a44cf930a260431544c98bbe1162242cf5114d63d4a0b2cec702c901be336806e883b107459543cf84d20ef21e1c1f3110a35221d8c141037a061c26442b98572254a14ccd5b0cb90a4e26782699cea39f212dc2c90d6a229a0eac4450281061659383190309071e59583ff03a9066e595878d07b101ee597898904d101de03b807b0722147439885eb0cf21a7c12e86330a960a6203bc07b072214743988077081a19e42f5819b165608cc59585cb038e136c5968391009e102427e84af1649071e00d8019165a0eb4119894710b501ee1d68b2a80ef01ec28e86a300ee047c595407780f613f405485eb0a3a229c1c881c703b2121403b825b02820ec4595407b80f60a4c1298b2480f72c9433c83910a3a1cc42f588a707860a4c05486790a3a1db40b7822b13022cac1d683cf00f6286c21787491416070c5458a8310ea09143dc43cf85262604054842f0ac50f0e2e2869f04ba176431983c30a96149a14cc5c50a4d0a4e33c851d0eda2cbc1e78299052617ba293c69f0a4e171a26fcb2d080213dc1fd4415943a137c2d741f383e60c3c20a88df09510e8e1d182c68f571ee436b479f846600fc30a478b92c209044d045e9906625142f486a9872a1aa23accb2519a61eb427f474b861e1e040ad47318bd6262a359c4290d650dae336836a8a6b14d439a46b38cde092c35946ff89522682378c26311a91aa66d489a08acf0ddc4d3442b8ad62ea42b340d1885615340684689965236ac1ca8db30ec519d632288c882b7056c187841511be078a32ec1a71ac610544428d4903c5145e2e089a50a7a352211bc517046d08fe2f185e50c6a151c11f4037821200da0afc1a702bd133e74c84ce8ca73a6447043bd9d320ef2323ce9711c118ee3ac86528c731d6474146058e96194a2fec74b1d0507d66e581f48bd3372c49841db83b6368a005c1db001505de0bb8da08bcb05dc6d145e382ee002a0d4c1a90bc9177e0d485e88b8306a46cf41f383e6178a2dfc1f30c09056e0ad85e2860b239c2fe417f82fe0c122d4c78b16590dbe40b889482f721ec0bd41438b82050a00ac01506dd16764cf8b2e8adf0b243ed45458eb622aa1dbc8b7076d09c64068270808f0644023452b848e1f7205bc0b71655139e1d4859c898f10a42b7446b89be1a22216c43b085911161d7846a842f147c10b440f92e615121c3c98911710e160f880b50ad10046008885886eb139c2ef401d870a0072189ca4d06e90ade72f816a846f18d411b423f817206ca11bc7ab0365088629d8a45098d069e0ad860482d7069c0b5817902ee334c0ad86a90442368c2e487050a8e046c6ca422b83462332111cb291b52142c41541d586ee138a0d3c16b02f205dc6ea834304421aa40ad8cd282d7))))) (q (q (q (ReplayFast.packedGroup 6 0x10b2020c02f004e2cb4595825100ca2c9400885db031e1914350824f06321014020874907221c3c2218455085a21ec4b9835f040e012416f4065804e00bc596869f04a2397c65f85bf1b2a09a40bb83890e0a1724595850d1cea195c3228d9d1ab62c9c6a3853d095220cc0fa89550e3e2c94350874900ca17a46ea8775116222cc27884550e1d01967788e751cbe25547af8f331cce1cb403282510a3e094c1b58b2e80cb194c34981af045a119a017c02f004e1a82017c027164a00bc257835f04a6286c4c08b2b00ee188c59383190bb6063c30b861d0c42183403486970d2200441dc86a700d615ac058809d06ee05141148065008221ec0fd80610476124203bcb2d004e2cac592802f019e375440980771ebe143472f8cbf0b7e3654134817707121c142e48e750cae02e44aa871f068e14f43a4885512e612bc1af82531de236746ad8f330c2e1874310860d00de1f9409a82330fda17a417485fb1cce1cb432986f30d2606bc11686c51e86259c7ab8487070207bc4ce82d51e6e059425a818d0af901de3a4885512e612bc1af81c3150601dc594818d870e118441a40cf8e920dbc3ba88bd106900be5958b2f031a00bc5978027164a2cac5968cbf043a37543b682f305fa0c0c25287750cda0da42f78b2908ba08cc29181990592033a10ecf331de22cbc1b68e5f0b7e3654134817707121c142e48b2b0a1a39d432b8eb306ce3b1c1a3853d1ab61a946a384a91b3a20cc0fa8955024a15ec11685e90e5a3aec767869f1ebe3d0c10e418d8d4a2c9a067c035084d00be5968b250e92009c3c48a2f165e2cac4c6884d12e619541bd861d0c4211bc0c6892d04660f6c23e802f052d02de05b8245019d0b1652881b10ea620d2134c1770bc5087e39b84b4815b17ec1bf86b680cb2c9c0c780ac804f2cac596802704a2191408f81d703b2136a013c02700c903ce18e878c804f009c079821f164a09a4128851f058a12cc59742c585ea1932134c8b70589048656c8120849f147c1288645031e0c6432d421f804e085c5928a2f085907e66ad86a2837b12f41e940f3965203cc597851f043d03ce01380f304a62c92079cb2904961914488406980d22c9a013c06501e6009c0de8d5b1b2a32fc1c48d9d0a7a12946ea85e9026906f629e8d95197e0e246ce8b291b560e546d987b51342356c65f8b250f5a13fc6694135997e1d62079cb27037a2c9c6ca8cbf071236740138d5b1a9212a41278d95197e0e246ce8b2d004e356c6a484a901e61d544c08b25070e2c9c18c818f165607e42ed842f072219b43228135164e176c18c818f05a610e43fd827b10f610f435f4135906a053409a84da849f375422c87ad074e334a0decb2f0d4a2caa09ac24f0dfa06f42b240f3965236ac1ca8db30f6a10cc6694027804e019628f82510c95009e0138b2f0d51009e59686cd004e01940798ef1197e16fc6ca8177071212946ea82370e0a02e42e18e75094e0f3c29e8d5b1656397c39686a51cce09a43498d47045a04d425a8b250f5a0f8466941359e663b1c1b683471ebe3af47678f43043903ce5958373084a1bfc07980f5164a0ec41c3867d074a108a032c981143632fc2df8d9502ee0e2438286cd004e12946ea80b9046e2cb475884dd1de23d0c1a3839110263b1c7af8f331656397c17286451db63b7438b851f13d627c43f287350dd208cc4008b25128216bc43f886312e617ec0d540279652009c12284c6804f0d1c5968cbf0b7e36540bb83890e0a178c6ce86890432170c73a84a7079e1b34409853d1d8e3ccc6ad8b2f1d62204432e82d71e86137477881af0d063d0c59482451baa26042178a1b068e0e4473a84a71ebe3ccc6ca8cbf1656397c3968e670d2619141168295124a0d3c4b384411eae144c16a8f3702ca12d42be84a91a8e0c642ed8135004e01940bd85fb0055009e3228a8d12e609140c7831900ca05ec438802712ed0b5e59789810eaa247426e82d712e225bc3e08b248dff0d1421246cd964e0c640c78b2b0bb607e43228251052a21dc3fd46bf80c2122a354c251098d1a9632a86be8037365438b870700361e2a2d6c7170b590f3e38f83cf0a1a1cca32dc87107450b4e59385db0cb5006e00d82d30dd1132607980f5099101961288011063218fc0328702886726843b7843283eb1d8c35481f488b333541d384588d472c9c6a3853d0dfd1a6e3aa86d0867f2ca4122833e826b092c55d813508c61c0a332c37d0e75196e126824f087221bc0a0463d8e1a196a2ecc6a50d4516b638382408a23222443c450191da1eaa264c43902f51116324866f0862261a219ccbf09910f3659483951b56365465f896109910e9e1d383cd0e961dbc0d44419953e204c54943cd8bfa0e9a034c06907150f0e597843307350e9e6d48db31652251436685e8871316fc1e14199833205121bcc1db0a8d0d8620c83a68667140434d8510837f29143b9419987120de2004cafd001102be28f80af165a2cac1a884450cda2c9c19081bf0e260664370856e848723fc2b741598c7a05620dac75b036908764b38f57090e199409b81af1e6e08747a2836082eb023442740af82ea2cb41a8884904a220fc19c853f0bb2187420580af066505d659683511092094441f81750a6e187420585ac82eb090c5928b290a8221244c083cd0d4205d452881b109e2) (ReplayFast.packedGroup 6 0x1f3c2ee41238246051a117c4fd08760e443368b2b075629141a2822f0b9a0a32032c065165d08be21d866d0eae13f41c88b2b075629145978ae313022c9450d8345051a284c22885e70bee00cc5188a9d15320a5a020c927048a01020e0c7490381080e0028b2502a2070650d84eb06b102961b68738800b00141c74053964e176c322818f014a014c438824f0289064e54f83910cda2cac1d5843b09fa1b242458a93016a0acc19d8a010ee505463a48b24825f264c59740818cda0e4421d84fd091602d459583ab164a25045978825010202ec379844f0ad21f845188a2914021f1c2e2869d0fda1f3c0a886db0b3902ee0e082e9079600ca040c9ff1406064c159833680cb25944f5873a808f124c3eb8e750e55008e2ed852b01010016002842911aa0942002c69f0a3e001200dc68f0d0e0cbc0f78393068e0da2002c6a1164a1d245978a1b04a61a4434b8b9d165a2cac1bf8023164a2cbc3508749173a00142a087eb08aa2352002cb25165e1a841bf8e5f1ab604d43a48e7504a63b1c77886910d2e2e747588b2b165a143465f85bf0f5a334c08285e51e8636543828005164a0dfc4a08b2f0d42286c3a48253173a2cb41c8866d16560b9c1818825003617ec11c82ad12e225bc593868108f213c4224812f029a200c1508521008e21f40c887e904061e6c1318481135616d4141401b964a1d245978a1b173a2cb41c88b2b012a0e0446a40059baa02e411b85c3000a204418a80650bce1cac4b18ecf0cd608b411783470c8a235434180d3065e07bc1c983690d1e0e7c09b85ff0e0e180425a824100360b346d48d4711da268a032cb250e922cbc50d8391165602541c08b9d11a9008e01388d50e32150408d8985085a0084278842f029a200c4108263004617ec23087a30f32231c46582dc804713c4410896f12e225cc4a083910c120fec330802b0de6008c01480650f1a0c4443a80bb14fa050c36742dd8e7e00ca002cd9505ba00121c0c9850042034c217897310590dfe5ce8b2d11aa015e1a885f907222c94595842d04c6015c304405180a218221b5c9670d8a0dac1b4874e831b1b9c0c643338bee0cf419943738532069c31c436f9eb21e021b5cf570b810da67ab878086cf3ce47a243439ebe2672197cf5f0c0508c67af8230863b1c7c32e431586ce1972187c71f0cc50bf61de866285eb269427d42e589de3af216ec2dd074d09661258444834312dc0d0412182422cba070c25901c10026519800885bf2a8420840ef915e03ba078c0f1076d0b76082851685af29143aa83e3068217c416a824c81030dec4d6808085ab2b5c57c8ad485a7287c54e8572857b0d0c2e48dd50236151a156c96f12e224e43aa88c2830b2c9c324837b0d5e176c040887b03090a8652488030b6d0a0608c895703120a0214dcb2f04d21fac3c7847a81132cb41c8866d0112098c522829a853f2cb41c8866d08760eac364829b91d20a3214bc35d0cc90a3647987ec84d32cbc57a897f07d5093e1bb8080849b209410d87e2836f0ab436b41ad95b606b40db40cb81961682122c8a511ea1c6a11dcb2f0e3206ec21f828a83a31eb465f81d0834b1f4c08f4097812e200419740f98f8a2c9c4098a1b01f21cd40d287f70fe21514326421d874a1384430857683f31ac40bd418d8dde06320fac6e50db107ce3aa88bd0a0506a64098a9f0ee611b40d4415b9106221c29a410582b60e22053c3ad0ba101de59281d31652091433c8027148a20945958391127a1d1c1b78a9f0da223a445e84f1020a19f41d682ef0d320d7c3ff8935009e02a41e483c7028a0b7414d8797014e01da0f0c7ed0a42117a0e8ce5f03c106a64b9806a83473b1c1b6857a824f049c3ce419f997e2c9466987ad0bbd0676763880c831b1f1c203858282ef12c44c7416d8e321daa079cdab197e334c18780f282cb0c3c6d94103802e1caa07ac29f0542122a079cdb30d75033e29d8a4506d502c6303890a81470db42d34097857a1c22017c187049a146a013c027165600bc5928b2d04a2193c32285f907221bc438780570c1210b203bc58b0c32161a036cb2906720f22017c02f09b901ae5968391085e0fea034cb2903460ce4337806c809703d4238828d000100be0258027165a17e4595802f0c9e26042178b25143616bc4b984af0722182402b86450a3e19b413187e50fd9019618a80f2809700bc1298b24805f00bc13f8b2e805f009c59685f9005e0144595840500d22cbc1bd806509b20f0c0e8864f08e2012a032c0270c9e2cb459585f9005e01442028b2f06f62c943a483910afe18241f98973059228343ef806480d32cb41c683a903390196051839a805f2cbc595837b0caa00bc5958b2f0caa147c3f28b2d081a00740a240059b2a351c0f98d9d164e06a41058004809326540814005928a1edc6ca85e9128a0efc00240418b66051a00ccecf0032258a017cb2f0852025c24f8468804f00bc0208b29083e191428f824b0c5e22fc59587e5004e2cb402486a500222cbc50d8b250e9213cc2d780d306be25cc1d1823308860ba4026817a80932cb4595850d1cbe32fc2df8d9504d205dc1c487050b92367402086890c0a39d44aa871f005e2ca420f8ef11b5636cc322851f049618bc1ca8347004e3ccc0fc87b50e5a191c592869f02da3d7c75d80491d8e3d0c0cf4049945e)) (q (ReplayFast.packedGroup 6 0x2ca43378b2f022e10d429c88a080472c940048027148a32fc2df87ad19a604142f280050a8e178c6d58d950dc62ca41ca8763043219bc7a18b2b1de20abc47182530e92287c50b8695165a39d42e18b2f1d661e2472f850d12e625bc4aa812500462c943a4878912e60014594824b0cde2cac19c8069054e065c24483988047356c1f887b50e56258c05280a3045a084c028868300e637544b0806f096a1a5c348861d0c4202c43478369046207bc1a18f5506ce22341bd80230a562c9c6a382330a7a204c11283dd065623042e981a080e72634522882506560b5a037c00516522cbc125851f099901465928a2f0e9203940be832d126e1c8409340498d0e0dbc03e402b95e20b4a002c02b11360012020c5f310a90016015800504a2131a002c041000a2c943a486170c3a183431080510e520abc51787890eca25bc0378a45103e0cb400483550ffa0124078406f800a010459287490f1225cc59682af0d2a28bc471825300562cac013808306f611bc29586df019a0344119888b074a2c9c30a87ef1032249c38e4051800a1884306861d0c2e01045928ef1005632fc2df87ad19a604142f285e31e862cac763836d00e63ccc0138347023637545968e750a1a0e44041809706be126c3b3806f048205140288d5b026a0bd405c82190b86036436f8749106a0b142298271135a2c9a06cceb305a206bc3418e5f12aa04940d1822d12ce0da411881ef06863d5438881371d9e258c075872a812f2cac00286170c1a18740398b2500821d2459680830722143473a8027023637541a38f3300560db476386211de232fc2df87ad19a604142f285e31e8619cc7598e5f057a195c16881af0d0603641e082bf0466356c0cc81350cb20bd405c80eb012d036602080270236375428583471e6600ac0028cbf0b7e2c943d68cd3020a17947a18b2b1b52152c05c8097128a03640b240f182e20caa028c5f900a103ae20d80d98716351a04bc36d1d8e1d2477886731d66397c408809680e71a4400286210c3a185c020802b164a29145968391128201cc4528ae50dbe112c3f58451153a2a6406c835f146228a43e1876702d2127424c80eb089a0a8c36a40d9964a1d2406c82da80e700140208b25165a2cac0158435148a1884311860d0e9203c44b9885508a22a7c5938073030903c60028041165a0e4452286210c3a185c5928749165603c43288a9f1026082422888e90eca13c414687230ae20d7c1aa8a0e81e32cb400280f107220014310861d0c2e0104592874900562cac4c08387106a19cc21786510ece0a3422b85bc81e32cac01584350c42188c3068b2700e60612075ca4508a22a6454e85fb0a1e08e40038827066a202a06cca0d132e0bbc0b88172812f1cac0d18963045a3b3c4b3813706d21c4404b40bb8c1221aa04bc2311eaa0d0c0f7407d868608c40f7406586ce0dbc11881eb06860d1c7aa40618e920e1c41a404180562cac3508b2d086a010429c88a080831a84449802b800a2c945958b2f130200ac013851f0e92286c020869f12b201f40e58b270d860182020c005165e260401580270e322b9c0208a1b02761644595894b164a1d24452851f070e0b1412988350ce616bc56a8507165a0d7c514897315f6073c4018969055211fc59380330bb6062c39885a9029e12c44f94041800a00ac0138b25165e0e1c032800500822cbc040c43b0cda2cac1da851f130216c40358b2d012a06541194041800a2cbc59283870056009c020806581d60b82020cb2b165a0eac336843b0722054427e87570cda2cbc01580270e320014573851f13022c945958a1b1296164409d828d13e201040194061965e1c645738749143604ec020402b800a2c945978387165600ac298869f00c21d2459680a7164e194441a4057964a2cac4c089590e9214c42f682530ce601ac596835f0cda015c4154061965e00140308b2515c629140e04061965600ac1da85310cda10ec59685eb072213f4146402b965e00145718b25070e2604596802b0c3218940328005148a2cbc571820300c101961298749143610bc41a83910916125405a8065025e250441080f1049223140a34061965a2cbc002802b0c4a286c30c8a4515c62c941c389810eae0e440a884fd091602d403088a50e32112c13487eb0e9a16443b4817108f62a3c4f3811d0fc21452030cb25165a0014015861d12820184409819280c32c9459680050056186430e86270c4a14dc29c8471165e2604571875700ca2cac1d58941072213f424580b50f2a054450d860f148a2c9c04080bb061a18fc37980f5070a01843e38249012e09f2015cb2d000a29145978ae3164a0e1c4c08b2b12820364129874914360a6c217885509e620d41c8897304a21d945188a29029a194441088230e9a2c9c19580f10632064457d802b0cda2604595862107720a3423185bc8057083c091826304361fa4290802a84371d24220844310f618fc10d83f4824719b4592876700ca19b45978a1b164a1d24595876709160a3409780b50bf6048a107c20f128503665928005148a2cbc57181c104a21a845968b2512822cbc00283870cda054421d87570c6e0364320822f0cda0e4421d84fd091602d43ab815116560eac5228b2f15c62604592879509ae0a342fd850f0832001c05d80330de60df42b4833b0e761f2c5188a0113de) (q (ReplayFast.packedGroup 6 0x8b4109801b026e1c5c11a877b0ab6154c2ae888d046601d448783ef0995011e5978af500462c94350874914362cb438c8009000a2ca459580970c3622fc22a842f0b221cfc2de8973012a01ac0238232812f147c0028041165219bc2d2864480fb05bc35b4069826a005a032c93d12a21b02023c0a90962158a020c023000a2ca4125860d00ca01a415c80410d42008a020c00906da2cac5928b2d0a1a3b1c0028dab197e1eb466981051b2a1b8c2df85e50a8e2ca41ca87630bc608642e18e751cbe2554187861d0a7e0fc43da804703463bc411682130e56356c09a862107221c2c33786970d22104c00e823300823acc4b18ecf009212d42ac857d1a9201dc6ea40418e9212bc020876680d30024032836d004618743108ec7000a2ca43378cbf0b7e2c943d68cd3020a17942a38dab1e862cac0e986a10d2e1a446ea8ef1017208fc3a48b2d1cea170c28683910a7e0f043858d5b026a01a403280230c422c9400486a1165a001459483910e161d24348824b0cde2cac4c084af018210bc24d8767009612740208509080a0f22034ceb305a2007400b8e5f10221cac0d18963045a3b3c109813700921a3c25a84a11a9201a41bd8b2d0722291454f8773083223a44b986b7012a0a340b7823306be0b0c44b8209109901a6799834700d1007611e82410a860072024cf431d6620440d1822d06da04dc347819d06ce1cbc0244065804618743108009000a2ca43378b2516562cbc4c0805b004e29145718749065603045968391085e0a3424a804b0bf6039c4748419153a16f4350869106fa12bc39d8a3106b9016e5978981004618743108009000a2ca43378b2516561c6457386a1095e1d2439e8a1b165a0d7c3e180c10a0e21541be8391016a0a344b880ef0b7a120c47386f9124e01bc3f7812911a1008e011800505ee2ca2028c33d0cd1012e59685e708060fea011c4dd00122cb41c8815100462c940028b29049619bc595804b0a3e131c44685db01c22cbc39e8719130219cc50d80c1085e0df4114834f136200ec11980a902ed012e011800516522c94125866f164e249c28f84c7165e1cf438c8277130219cc50d88550f3204e40fa813b0f42092407786f880470014594824b00460014594866f10c9008e0028b29004610ec10b4023800a36ac65f8b250f5a334c0828d950dc616fc2f2854716520e543b180271cbe002473a895516562cb428685e30432170c522832b0e923bc4011824b1d8e3d0c18c804b13022b8c50d8673018210bc42a8a31145225c44b780511d62049418a805b165600145948023004e29140258981165a06a420283ff078e0d5a02dcd49033e1ed439589631d9e18d4116821300da016c1f181f311ae1b2c126813f1ab6116c24283fd0e7604dc341871512ca1a3c032865f118215642fa406d80123b1c0028dab197e2c943d68cd3020a365437185bf0bca151c59483950ec6178c10c85c316562cb42868e5f1cea25540928315033e1ed439589631d9e18d411682131e86375408583cd1ab612d42ff839f0d1e1a1c03288c10b5a0602028cb2d0cde10a420981e080970014594824b098e2cba011c0051652092c0368009004610ec0138a45000a2ca4593824b0cde2cac59684fd00962cbc4c08051108606a2036c005165219bc4324051800a2ca43378009004e092c22e81f10325012e43384350a722282011c027148a32fc2df8b250f5a334c08285e5000a151c2f18dab1b2a1b8c59483950ec608646a3819f0f6a18ec1058b270a7a2a7c12580091d8e3d0c5958ef11cbe2cb473a84510cfe124c286872b12de011c260831d1baa15f425a82e51d9e18d41168213004626040d4840507fe06343bd80fd00da04dc3418d5b0d1e08340324023898e2cba004c51f00a2008c0028b290cde2c945958b2d075600244098825104e20844148b270956176c12e86a106ca0ccc0258317165e0c24185826d04ee0c8c3a48a1b02da1cfc47783d5033612ec308400980a21a840028b2900a20024125866f0fa9002659280051652008c0288365165e092c5958b2d06a62604350800901c2012c03e8749021e28bc0484009800a2c94011805116520d945978ae71302002438c8b27124e1d2450d8799024208ec3e587c90de902465978ae70e32286c063828b12e225bc37c407d83e224f41864073964e2a7c40988fa80df249c2d940698e223d54024405180a22c94129827f165d01460028b2900462c9412e8253165e28bc3a4866f16560d4c37582af11c626344458a1f142e1a545968789086a25cc02888ad10422634592800906a61d240ef832b04220b540b782f90e82248c49b832d06020aac42f82fa80a3147c4a5864300a2176c0fc84370199014601188ad10422c940048b2b164e249c16187ef043a0fdc23283d50aea06b44758a9b03d1008e0118b2500a21a84129877d165d01460028b2905ee008e01186a1165a009c595805100461464592893d0e8e043c0028b2900d220945228a9f0d36257c33f880e80d32c9c034805b06320ccc059824b08621364324828109aa02dc0dc84f50baa240c476897b04fa0794048803504b101a64c68a2f0e8e2cbc50d80c715c61af44b8896f06260d0431e864c80a300145948b25165a008c12580270e9228bc4c68051018e2b8c322836510620d1407c8447088218fa028cb2b000a) (ReplayFast.packedGroup 6 0x2cbc2bd863500321dea02dc2390aa60e8202bc88d0841000e2cd85810005014e14c8d5b164e351c29e81e3122900ae495802a8017076c005405186e6076a00dc22d0426006a024c683045a259c1978369072607ba020c52d0882139a013c10312c50026116800880470994133856e80131a14345832f001207ba00ec72713da197a004c393068e0da2002c005165200243598b25165600245978531000a2ca412e801d0d3e0a444c28023143625643a4866f0c66283c596835f01ee110c2f589990722012c3e985c7012a035c1fd84df0b9e08cc28480988047001459480090a62097413a801d803a2c9c0208b2f0046009c59680090d3e14c454f85eb00ae00145928b2b1302286c4ac87491652094c40986730b5e10bc54188990722229c0e1834f009e02240b7805d03b20d6c43a4041801214c45978023004e2b8c00e8b2713021a7c5928b2b10262a7c07c8b2d085e0a7a011c01d164e2c94597898115ce1c640118a1b02761d2449387990492002440981bb14f616ba011c01d164e2cbc4c08b2500460d4c3a48a2f00de0242011c00901022cba00ec0090d3e14c459580a7165900260208429000a2ca412e892f000a008c4098009164e2ca412e8b2b10520c6402940099656008c4128813164e01041ba800906da10a40028cbf164a1eb466981050b7e375411f85e50a8e02e46a488211d8e2ca43378dab01e618ec3a483651de2397c5968e7509261cac286839107820bf43eb870b034608b41098047003a014430e853f1ab6128425a82e51d9e012441a86730a6603ba028c0051652010412e84c6808f17dc0284041965e0014592802310262c9c410882700122ca459580410e92058450d8a0f165a0d7c1c8834f0bb60384437856e808301040028b290046209412e8813164e20a4337843b0d420bc431540418046209c59788210f7e3ac40028b29104a09744098d49164e00243378b25165601040118827165e20843df881300120014594866f164a2cac38c8ae7008e008c0028b29104a09744098b2710522cac21d86a1062e147c2648611061a0cf45968391075613f402588dc808f12bc3a48a1b01822cb441a87770b220e440778033016a10243e1898f0c4a12c420e4041804e0c6457180411de212bc3a48a1b018201b4596835f106a188430e8391051a01ec1be80a08083009c011882510262c9c414800916561a8417880b3064e2cb43a2822e8047011c13f8009008e0db45958023164a010459386a100b6009c596850d1d8e32fc2df87ad19a604142f280050a8e14f46a3820b0fb6178c10c85c31cea2ca41258e5f12aa0c3c1ca8dab02ca36540cf87b50e561f5c0d18ef1045a084c1c880cf0ee625cc54f86f708521d24337861d00ee14fc1468dd51ab60d7c0e8867305ca3b3c024405b808e10a40028b29049624bc65f85bf164a1eb466981050bca00142a385e300822c9c29e8d4704161f6c10c800900fa18ec493804706da10a401186a10e923bc47638b290cde36ac595861d11f2397c6ea8b2d1cea2554395850d072214fc18787d71ab6068c250822d096a084c1728ecf0092286c36c8799095e030447787a106be1d9c14680ef08a617ec16283c51525011e592802300822c9c35087491a8e00240028b290cde2cac5978eb1165a0e440238b2b00462c940208b270d421d245978b2d0a1a32fc2df87ad19a604142f280050a8e14f46a3820b0fb6178c10c85c31cea3ac477880091d8e3d0c02d892700fa01bc4088e5f062a1cac4b18ecf0c6a08b410980690fe603a400d40699e660d1c1b54047804e01a45228a9f0c42187425780c111d20d7c1464041800a2ca41258041008e10a4497407d841636ac5948105002e05fc6ea883f1ab5011e0208023000a2ca4125866f16563ac40238d95004e0e5403e80051652010420f407d965a01a46a4831900fa375417985ef08ba08cc5978a1b0a3e19d438181a9013a295c52d83d080fb002476380051b5632fc59287ad19a6041437185bf0bca151c3b185e30432170c73a8e5f12aa2cac596850d024a0c547788b291e86251439589631d9e18d4116821300360e7c2ff822b043d01a60048ec7000a36ac65f8b250f5a334c0828d950dc616fc2f2854716520e543b185e30432170c73a8e5f12aa2cac596850d024a0c547788f43033e1ed439589631d9e18d41168213003604dc1cf87170e0e17fc1158241096a356c2ac40479d622cbc0208023000a2ca4592824b00123b1c3378cbf0b7e1eb466981050bca151c2f18f4316561c6435086970d223bc43a48a1b165a39d428680471e660d1c28f822b111a03846ad813500d214f403786d9118e1f6c72f88ef0f9a08642e18955024a0c540d78683065e07bc1c9836912ce08b42bd8717046a1dec1198075009a1bc2034c0051652038459585db00d221bc1314069800a2ca402088fc808f008c59286a10e922cbc50d8b2d0d221a5c38c8041000a2ca43378269008e14f403781f50db2231c477883d0f9a01946ea851f0a7e01a421687a50f4621fc03e887880d33ac45958b25165a143473a8e5f197e16fc3d68cd3020a17940028547017225540928b290cde169429f80971ab601a204bceb100123b1c5928b2f1cea2cac596850d197e16fc3d68cd3020a179400285470bc6397c2e48657062a3bc4594866f1e861cac4b18ecf0c6a)))) (q (q (ReplayFast.packedGroup 6 0x1945958b27029a176c01a401b9656006c59388ff0bb600d200dcb2f00062c943b086d3115213c401140198086176c0e383770379005e27685d70d220562001c77d0005005642e8b25145e1d2424b888b0f061c92005c15f058d002659385db00860c8447f864306f613a42148015011e21ec16486cf013e032a001c00300163754057800900a6334a004cdd5000602bc6ad800919a60a640058b25165e2bd4594825d003235240f1801700561c6400d88bf11a9006e5978a1b09e604ec1fe8a311452007200cc0190d22006a011c7490cfa214a00dc00316522cb4480800907222a7c4098671164a0974595851f01c2010420587490036204c5978af51492296c0ae8869117e27f402d401b8ee6106437b89730742198426f85930aa614243878443102900660578dd5165e000c004800b165a0e4466982990a7a005c5958043165219c457a825d1ab603dc00c801b09fe286c01d80db01be041c175840b0d6a008c34684cf03ee1cfc137403b84ba03dc02e401b87220974674851f008a1ebc0e2812d04c2234c34680fb02c607dc064826e80172cbc00582531649002e6ea800b1a8e05e400180af1ab62c9c29e8845047e076c2a380b90c7624040048f431d8e3ac45978b2b1de22cb473a8e5f0a1a2044395831512c63b3c335801b026e3b6c76e89eb13e201ca011c2610af1006618381c51075002e59585db0086000c594800904ba2404596804100323b1c7588dd5015e2404001800919a6069c14c823f1ab601442a380b90c762cbc5948671164a2cac02185db1cea204418a8b2d0a1a3bc440982df00163d0c49286970d22147c1c88e5f0e56258c767866b003604dc76d8edd0e2e1ba41198881001a16ac1ce83d902de155c2c4401991fe249428f802310520062011c019039221ec13188410dc2016c2ae823312e60f6200cc8ff00de1a4434b80410816176c021832104ba07f404f83110ac2157c2a4833110820ebc30f803b03360fa41f28233015212b4246400d954e2aa41d0859306b90026597800904a62c92005c67104ba18c403784430882003c0bd400980062ca4595806d015e3754001800900ee2cac0018b29165a010400580db0031002e5958b2f00062ca4592800900162cb4020869104ba286c011897300f617ec26585930b2a03841c886f109be0034034407b815e2cbc0018b29164a2cb45958a1b0082008c4b9881304ba0384378800d0392187c40a86c70de607c4288407780a6334a036cb2711fe0c842ed8b2d0082018c437806c80df19c412e8631088201da034c5091029008e28f86750b5d002e0018b290ce209743188441088637540578cd300a6002c00cc0df02f5002618d8b2b1202000c5948b2d0a1a39d46ea80af1ab601bc34b8691004601bc3488697165624045978003165219c45928b2d0a1a39d47638eb11baa3bc40578d5b05be397c0b5872b0cae258c767801901b6037c669827300a2151c05c881100d20024040813680333ac4595890100062cb42868e75015e397c395896302d6195c7638dd51de2356c0448ec71d622cac4808b2f00062ca43388b25165a143473a80af00de397c39589631d9e05ac32b82df0d221a5c0208dd51de2356c09b80911baa356c00c80b906f20a6466940198cae1a4434b8b290ce23b1c03e8b2f1db63b744f589f10e6a204c594825d073a05bc03d831103e20062048cd4702f222140ed8547017201f4040408980120a4c05c83790532334a011cb271a92176c0bc8cd3053201442a3823f0172008a004cecf1e660c5433581af001102065978edb1dba27ac4f8873508b6223c40986910d2e2ca4338839d02de0cfc1a681550ee2006203ec51f00d1006643c86ef1e86006203dcb2904ba0bb413c887a80ef102c005406f80060bdc594406d82ea21ea011cec71e663ac47a18925068e008c0c7836280d33ccc7588b2f154e2aa41d08f430b260d1c27c802280a736ac59480530bf9016e336851f00b61c3a02ec63f0093110c356404584d603dc0e4857880473bc432b8811004500d612880348007000c5938b2b0bb623fc1c78b9d006b21bc3784023862a15ec024400b84ba19c40f684430c61000e4808003165e2c9459680af072219b42a087eb10262cac28f802300162e742a785530aae1e1c387875d0ebe22fc01080450b761a544c84023872219b454f87f915ea150428f800b0b36154c3168023029211ec22487a680172a7c4a0881307422014549825f05fd000e5978b2504a6017479980af1ab6334c14c800b165e2c945958b2d0a1a240429e8eb11baa3bc4763867100d23d0c28f83470722000c036851f0082014417a87b903c6182c221831b1a8e03842ed817b031e21ec20582c90b2e00d4142848e80db02e40d98e5f0c0a0b440d78683065e07bc1c9836912ce08b42bd81251cea2552034c2f700bb2cbc5928253071e2e740578901165e2c941a3851f1e8637546ad8cd300a2088c05c8da91e660a640058541165a204c2858eb116563b1c02083910cda000c02e894500a60c8402185db031e2354221887b040e22243a4845512e225bc2788143100629f41ce400390263b6c76e800313e227ac1d088050e6a0e7202ec1b31de218ec16881af0d060cbc0f7839306d2259c11688110af5006679983471d8e3ac477888110e560c5400c8049835e012200ccec71d62) (ReplayFast.packedGroup 6 0x8cc01286950b5e2c92012c3d307ae02fc1d782c90af2102c131808d0d2204543a18059017a1ef200cc0090bd625bc4b98007164e0014595804300162b0c58085f90bf6000c194801d158a19ec00c800904a22cac2f58b01000a001c593800306522adc562869509d22cbc019837d01361c0a00cc019013a1ae4278817110061bdc290818f073a08040c180c4803309444b98b2b0bd600640128b270a42063c414889104f60a0c02a86130156030a012c0330efd00665958b2707ae08cc0c4809f03ba0a0a005c0090bd617e42fd8005000e2c9c194801d156e2b0c5628b0106be0fb41f38b251656010c005896f004a1a5423584e90eb61d445978171100600cc290818f073a0df400c40259656010c30a401983f604ac240400b952a12e44254009958a002c4b9800906be2ed443540098cf62c041c880050006001c0058009164e0ca45618ac5005600f428f8585004a02344868b25165625cc1d58018804b2cac164807f004900ae00e867b0a3e1082012c05f09a500662d78695022a00c405d4009800a2c9c19488f303120024307862707661ad401680ab004a0812005c0070cf600740058019000a000c1288b2706520e4459585a911e6002429b860f10f603fa00cc391009d002e0028007164e002c592835f16560eec3a4846a80170e4400e867b000a000c0038b27001600ac0a28b2b04662b14592874900322caa015c251000a0ca447980090c3a228a005cb2509fa0d7c0028ac517de1d8450787910f25002612b8005011a23cc3078808800f00ac2218441000e00545954007902600ac2148b2f0c4a184c00e839115862b1433d8b2b008a015c5618b2b003a19ec1c88005000600ac3098625008a08cc00b8429165e110c18d8251156e2b1457f8afb074a2a7c54d8aa1091e00fc0038b2f0bf617e42e689730c2a138c34a837d01360e0c13d8555164a25ac1ce800902b5001e2c7858502de001c4b9806a800f001c20a8b24800f185400582c906fa15541a8827b0b3e026c09e828f06921de4003887f0de60fcc282805080570014001831b04a200741c88ab715862b1457f8bef0cf6204c01580350d2a00ec59584e909da014c30e860d0d2e01141198057074a2a6c550805b0b9a179c4b9896f09c60df404d838304f60d740c88b250ece23943a8846a80b701ac4b984bf1649015e11986f7151e25cc035405384a21f7201dc67b04a21a7c2988700806b19ec12880350d3e14c4380403590262b0c595867b000a2adc01580030636094400e8b0107222b1457f8afb0a3e191414a80170d2e00d41be8377008a08cc0a2803f0c2a25cc2e68473151e132c54d85930aaa0ee404d859f051e0d740038051092900d600280031586191428f881304a2007433d803b10262b0c0028bef005613740c888e5006900ee1d9803b02be1ecc1d288168077103401d803680a313dc37640458fca23cc54f86f68077022c2c64037884210342fd8521083215b201ac061164900ae0988b2a803b007418d8004803b0014001809316020e44562867b005618a400e402b9356094432282e2803b10a43098b2f00f2055c217848c8007000c59680e3165500264f1834880072c9400181d30011005634f81a4801b19bc28f888d0f3e015a004cb25165a000c59580af0a3e003459388ff0642010c2ed8009002a2cb4006800316562c94004801d001a2c945958b2d04a6002200ec01d12e62cac47f8b2d0082102c1c8800313022c9c2ed80430a3e005c015894b085e00cc1ef834f00961984034401d9302286c2d74015965222944a085410cda01041c8840b002a25cc4b8896f04a213c40e381b102e22394401803703220854121826303f6021c240839d10fe17ec35b82cb035500560048981143616ba004c009165d00365928003007601144b8896f003a2ca4001803b164a01144b8896f003a2cac0018b2d015e204c00a803b164a01144b9897112de094402880351d62147c02380170cda2234799850d056e39d432b88e71cbe3b1c1a38cd3053200ac7a18dd51de2356c1bc80b912aa049418a81af0d0600344c0894b0d4d00762a08304801b397c73a8cd30532356c1bc80b912aa049416f8ec710260d1c5928d4700a6078c395801d12c608b4767896706d208c40f783431eaa1c4409b8edb1dba1ba400688810fea0e7409981cc806b13a401a40518006239c59683910cda204c28f8b2b002e00ac5228a9f0ff2106447486b70742025433084df02de164c2a7855711b6138c0da8541046602d459480470a120b043764045800600ec4c08b25143616ba01ac51f0cda2234321837b085202141e08233001606641d280350f6500ee3f38b2a806b103c00d4015964a094c00a8b2b165a000c4098b250056238c5178b2f09d2190c1bd8035064a25cc3d983970a3e19b40414035965e0dec32184e90a3e0e940af854d072d0056592800311c62cac015898d1026147c00b8b2d148a2b9454f84170ee623a4594897312de094433788e70e9a00d40ef8014806b2ca40b7896b0b2a164c2a7855709c61014200850909a100ae59685eb16560eb4298869f0b96047c0ec81d7004e0694293840b1332025426d8263010e154411984e2804f11041b88474804705bc056401d9d8e15ec31a87170e0e3b3c1208026800709fc001401b875e096a001cb250006006c07687610212)) (q (ReplayFast.packedGroup 5 0x10c3228251000a0c6c13d8191001200045948971001e0004594876513021b72007c4f1036220ba006ca1b0b5d002659580050636008a000cb2d002a010c002800d063626045958023003e1914294801704a20024007800513022cac0008973082a004400a8005008600244b9851f06362cac01181bf075e0ea4322814d002600d40c3801d085600942fd801a804b0aec15a8973002a001400b8645119e16e437d8abb149e08841be859f0ea2164c261804702ce0d2c0a94011808a0b22000c0050086191412880010026061c08980248003001459580430c8a0c6c011801f0a5208cc000840b004e052401c80290f7600441d282e906be11ac3ad81b111d2216a008c00d16560014021801f0c8a14a41198017038e051442d84e50222043418f8075056a0aec06a8010804f001400080450281003e0078005011a009c18f400f806213a42728b4f082a25cc000803706361914007852f006a00bc00e828702020a9201bc85710a2102c0a086970c2e187414e804d066201c40e383770ba6131447680dd006e0b8c1fc8abb0bc100c62918b2b05920092013c0050636036c49f829d05121aaa012c043000a2cac00f86450a5208cc000803a80231494284869705610006595844100010026595831b164e018c47f80110012176c0e482c90061008e00288291026018a006c00516560034113881b12122cb4006822b1651003659589810086001449e800d004a22d4033801180222c9a006c015165a010c3228005165214a45958981003e08cc4128761007a25cc4b8896f004e1f040068b29007a25c44b7834116562cb44b980270cde010c32280050a52260400f8233002e092c412876114fa06c40a5803b09ca11ac1af82e90de6008c0238391009623b2011c2e30b3202d40db400d801a11ac1af82e90de619bc0218005003e19142948b2d104a0e44022802300ae20dc00c400d8a3e2cac006861511d2148401f8979091d00ee28f8b2b0f7618540a0803f0076211a01ec4dd0ec2215200dc0451656006c01e404581b60122021c00300090056596864504a21a7c14a8443088200545954031965619140018031003e14a4403403d8006007c006403b8006007c2064035848e23c2019cae30bb100965718007004900c618d855d0ac20dc437e8913028100460048b2700220062016c4a306ee0d82015c4f70ced009645a874c80471ea40118920803b1bf440e814080330c6c593887b00c5002e40282fe800f001c59640098c8a0952003c00b158600242f585f70bce17ec0028007164e0ca400e8391158a2cac021802500322c92012c5c5151a2a5441483a504a2038c269809f03fe) (q (ReplayFast.packedGroup 3 0x843a4897305d2034c025806b0de617ec005803f009a185408880028017103400789410015003e59480710ace00b423b8500800f094434b8667000d003600b86450232003441c800e8027193c0ea4011800a2cbc59584e906f61ec2001c0030039000600087d0801f000c18f400d8f0a000e0018004801300042d240078c66000600280010fce2caa000cb25165a00045948007000a2cac00b804306360944322804100120274049808d0d720064006897312e21d9427881b1006605342b789410a3a200c28f87e50322079c2d182330fb210ac16c82cf009a164c01582e8801b13744c08a1b0b5d00264c084dd001a) (ReplayFast.packedGroup 1 0xb2b000a0c6c5928043000a2cb402086450a3e19b400484430026008c00c8011000222fc2178007001a005c1288a1b0722))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840080050000000800020000000000800a0008000000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840080050000000800020000000000800a0008000000820000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840080050000000800020000000000800a0008000000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 87, 101, 103, 115, 157, 175, 204, 206, 219, 230, 235, 250] 0x4000840080050000000800020000000000800a0008000000820000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
