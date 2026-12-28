import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842f851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2744d81b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021e43a859) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b8a7)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc6d8623e)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21c434867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xb6565234)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x103163) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1378be))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1be36c678cb)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c698c3)) (.fork (leaf 0x108a0f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf616c1d81b)) (.fork (leaf 0x16629c51883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x12223c46889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xce595242)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x6a054)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15226444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbf57723a)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdc5b1360)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xd619c31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635469853)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1422744c821) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xca58d240)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e470881)) (.fork (leaf 0x1be2844f897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x2023846f8d9)) (.fork (leaf 0x14622c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba56d236)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61ec39863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10c145) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd95ab248)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d85d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235462895)) (.fork (leaf 0x1021c428831) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd1d9c336)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21b43584d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1962ac45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc357f23c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18e31461883)) (.fork (leaf 0x1021842c851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17e2ec578ab)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f891) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744680d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e3346588b)) (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043c841) (leaf 0x13a844))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb8569236)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x124898)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1a433863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x102a03) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1be36c6b8d3)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235469895)) (.fork (leaf 0x1021c437869) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x122894)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623445883) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc157b2f4)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x114a27)) (.fork (leaf 0x1422644b889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x10915d) (leaf 0xdd5b3364)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x118629450))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de39c678c7)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23a473869)) (.fork (leaf 0x13e23c4580f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x121812)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61b43584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x85)) (.fork (leaf 0x1be2844f81f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdb5af24a)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13a2544681d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3783f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb4561234)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16626c49883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x123896)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19a2444688b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc4d82302)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e634c59873)) (.fork (leaf 0x13e2744d893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023045e8b1)) (.fork (leaf 0x1021842e851) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e42c839) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2ec568ab)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1341680d)) (.fork (leaf 0x1822844f899) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc758730c)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21e434867) (leaf 0x12b826))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043e841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11b806)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61dc39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd65a5348)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca354668c5)) (.fork (leaf 0x10a163) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b2354698c5)) (.fork (leaf 0x10c16f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16224447889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcf597242)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da344668c5)) (.fork (leaf 0xf61ac3184b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e25c4781f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc05792f0)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b45588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c678af)) (.fork (leaf 0x115197) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619c31823) (leaf 0x1288a0))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1ec3985b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba354668c5)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844e891) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x15e27c4788b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xcb58f240)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61b435863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x20238460881)) (.fork (leaf 0x14227c4781f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14624c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbc5712e0)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0x10d613266))) (.fork (.fork (leaf 0xae12423843) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12581a)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31847) (leaf 0x12a824))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb355f2bc)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a895)) (.fork (leaf 0xf61dc3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625c49883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd2d9e33a)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc3d802fe)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc33837) (leaf 0x13583a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e2444788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x120890)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1b435863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4d897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220430841) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb956b236)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61dc39853) (leaf 0x1338b6))) (.fork (.fork (leaf 0x102145) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd85a9248)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c31847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x104a07) (leaf 0x138840))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb155b2b4)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea35469895)) (.fork (leaf 0x1021c437831) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a224446889) (leaf 0x140850))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd159b244)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19623c45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e88c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc3585b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ba36c668cb)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0x10416f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14e29451883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcd593242)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61bc3582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x87)) (.fork (leaf 0x1be27c4d897) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15224444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d80a)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2744681d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb5563234)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61d439853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19a2744688b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11f88e)) (leaf 0x1161b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe0dba372)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1021842e859) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e434859) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622bc568ab)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758723e)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a433829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043e871) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb6d66234)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2744a893) (leaf 0x141852))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354648c5)) (.fork (leaf 0x105163) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2744d895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1de3ac678cb)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c69893)) (.fork (leaf 0x10a16f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1422741081d)) (.fork (leaf 0x1662ac51883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239454869)) (.fork (leaf 0x14224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xced96242)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x79072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbfd782ee)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439835) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619c31843) (leaf 0x128820))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844e891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xcad8e240)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1d63346588b)) (.fork (leaf 0xf61b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023c470881)) (.fork (leaf 0x1be2844f88f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023846c8a1)) (.fork (leaf 0x18622c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbbd702de)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d22c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd9dac248)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba35462895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd259d338)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc357f2fc)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1722844c889) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdfdb824c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19631461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13683c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac578ab)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2444788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x120810)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0x102169) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc70881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c6789f)) (.fork (leaf 0x20220438841) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb8d6a236)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61dc39863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd7da8248)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x10317b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c437851) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd0d9a244)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1be27c4781f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19623445883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e80c)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4768b1)) (.fork (leaf 0x1722644b889) (leaf 0x144681286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12681c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c69893)) (.fork (leaf 0x10116f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e821) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x121892)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61bc35863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbdd742e6)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2744a81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x139842))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd45a1246)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15a2744688b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f80e)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b23544c859)) (.fork (leaf 0xee19c2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe0dba24c)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842e821) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c6585b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac568ab)) (leaf 0x1da2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc7d8830e)) (leaf 0x17a2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d21a433829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb7d68236)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b857)) (.fork (leaf 0xf61dc39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x124818)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca35462845)) (.fork (leaf 0x10c163) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a224447889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x122814)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ec35863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc0d7a2f2)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x110619268))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c5786f)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x10815d) (leaf 0xdd5b324a)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8c5)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227448821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e23a473869)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x18624c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbcd722e2)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1be35c63857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12589a)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2744a88d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1d439863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622b41882d)) (.fork (leaf 0x1131a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x123816)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x18620c21803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc4581300)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646a899)) (.fork (leaf 0xee1cc2b837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe05b924c)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 5 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a631c61883)) (.fork (leaf 0xd619c31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2444788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc9d8c240)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61bc3686b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f460881)) (.fork (leaf 0x14227c4b88f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x116a2b)) (.fork (leaf 0x12622c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb9d6c236)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0xf61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x109145) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd8daa248)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde19c31827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746a89d)) (.fork (leaf 0x10817b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021c436851) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16228448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15626c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc2d7e23c)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1422644a889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca31461845)) (.fork (leaf 0x101163) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x13783e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3ac668cb)) (leaf 0x17e2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c69893)) (.fork (leaf 0x10716f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16629451883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcdd94242)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x5d03a)) (.fork (leaf 0x13e26c4781f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da394628a5)) (.fork (leaf 0x19224444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11d88a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdc5b124a)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ba2744681d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043f861) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5d64234)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x19222424809)) (.fork (leaf 0x1822844f89d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x13a2344580d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc658523e)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be3746d85b)) (.fork (leaf 0x106a0b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12781e)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17e42dd438d89160d421c5c75f0d49086e766821b1d9d0e263ba877303f10de63b8876f03f10dd63e785fd0c850da637389ba86cb1b7c4df4363838e07fa18cc31914c10d263f987bc868f22840fc434586a62b141a7433b8436141a198c4db14c50bee18082fb03ed0c8e50889fc86431b14397431f881a13d426b430f91ca0c3a18ec925123e29ba18dc389071607da18cc1b1117a0c3e47481fe861b1b1435243058e722bfc39942f7820e04240fe42f589ee024c11242f389ee135a178c82305df26444b242ed89ae0bae1c2838303ed06c653088b9036222f2174c883122d0b5e1ac835f03f90b4e7778efe84bb09746a342cd84ba3512165c25d1a850b1612e8d408587097469f42218442317a160c22118b90afe1108c5a857b088462c42bb8442315a126c24d18a10ade1268c4e856b093462642a9849a312a153c24d189109461288c32854b094461842a384a230ba150c25118590a7e1288c2a853b002c611429584c22f42149c261179d0a461308bcc851f09845e5427f84a62eba12cc259173d09f612c8b9c84b7096c5c8426384b62e3a127cb8104c6093c5b9427b84c62dba13cca590d6909de52b82ca82a3296c0a8407f94ae01fa13ac9131642245a139c38103ed09c6246826f8d7e1cda136c48704d70b941a542698d121a2c53742679ab60b9c6ae425d9a76000469e402b864e00ac1974257974e2ea412ac5cf14c10946613820f1851093662286cb188d088e61a8aa9186d0886629821318a904ae60a8c1315462faa079c0f317fd002e0058c0f17fe087c005825f04c2303c0958bc117a22f8c005826104a6303c0958c1117ee2fe45f58bdf179e099c5df421f97aa2a7c5eb412b97fe2edc5498bb8801709a4095826117a6097c5e2825d176a09645d28223044209341288255043e002c77e8efb1669002e0058b42843f087c5a8425584aa2d6a128c25116d109361268b78844308845c4422384ae2e5a095c26104be094c12c825b17ce2fa45eb8bd117822f0c5dc8bb1173e2e44135824f04462dc45b98b6d16c204ac5af426b9702196c5be426984c2097c1298bfb17fa2fac1328be317a22f0c133cbaf174e2a345d4426597d62f5454c8bd684c7098c5ae820b16bd098e1118b6084c32f1c1088bc884bf094c12e8bb284a7097c1308253049e088c5c18b8516fa2dc45b98b6d16c204a45af426184b62e4a12fc2591741097612e825b04ae2e5212ec2591745096e5c58003171909665cc820d1735095e1108253170d0886126822116ed0936128824d16cd094612a825116b1095612a82571df63be4599425780162d0212ac21f169d094e110824f16e90886126822116c90936128824d16ad094612882531df23bdc598425380162cfa128c21f1699093e110822316c50886126822116a90936126824f1dee3bd4597424f80162cf2126c21f1695088e1108b53044609347798ef1165509360058b388447087c5a342218442088c77a8ef31659088e0058b3a84432d2410fca5b1689002e52b8b3680130024570800a843b002456f800a8437002456e800a8433002456d800a842b002456a800a800f0024560800a800b001453f80068427001453e80068423001453d80068007001453c80068003000453b8002841f000453a8002841b0004539800284170004538800283ff297452c8a6a83fb296c52b8a6883f3296452e8a6683ef295c52d8a6483e3290400541ef947e002a0f0ca3b001507764f5800a83a3254400541c7907e001a0d9c83d000d06c641d8006835b20e4003419d906e001a0c6c835000d062e40580028313201400541878da6001a0c2c6cf000d060e366800683031a84001417d8d3e000a0bdc69d000505e62fa800682eb17cc003416d8be2001a0b3c5ef000d05962f6800682c717ac00341618bd2001a0afc5e7000d05762db800282b716d400141598b66000a0aac5b1000d054e2d78006829716ac003413f8b52001a09ac5a7000d04c62d28006825f168c003412d8b42001a095c569000504a62b38002824f001c2b280048247001c2b180048243001c2b08004823b001c2af80048227001c2ae80048203001c2ad800481ff000c2ac800081f7000c2ab800081ef000c2aa800081db000c2a9800081d3000c2a8800081c7000c2a7800081c300242a4800a81b700242a3800a81af00242a1800a81ab14e400440d38a6e0022068c5350011033e2988008819b140c00440c9895a0022062c4ab0011030e25480088183129c00440bd880e002205cc405001102ce200800881570bd400240a985e60012053c2f100090296177800481470bb400240a185d2001204fc2bf0001027615d800081370adc0044099856a0022041c167000901de0af800480e30574002406f82b60012036c159000901ae096800080cf04a4000406581560012031c0a900090186053800480bf0294002405d8146001202dc0a10009016604f800480af0274002405581360012029c0990009013e0388000808701bc000403580da0002018c067000900b603280048057018c002402980c20012013c05d0009009602d8004804700ac0004021804e000200fc025000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e00080150005003600080110005) (ReplayFast.packedGroup 6 0x97612e82a90abe34aa154c54b1a710a8616682a10abe34a2150c54b1a6d0a3e165828f0abe349a147c54b1a6909f6162827d0abe349213ec54b1a6509ee13d82bf016e30f415a427b8a7631a2131c263057a0aa41508c3a84c714ec6334257851e14dc12b827d04c609ec2a645e99c4e38944948a6085db298c27982ec8ab7298c27b82ec8a1b37f46ff850d0ab517060008855105e204a2ddc20d0b8216ea039c20d00f201ca2f3ca5f0fe6155a298c0010a61023e10680af011e01ca294c20d0a511796106809300e51306106807288cb13045314441828a119210ac21511de25521cbc60308810e561068394801300241cb438794c60e1c179430d841e0c3218fc31f14c5178e60a8683182517861d38a910741177e3228aed0c95137e4898afb123506960d18aa70349136e53184df15a2136a056c2110159175626f8a6289af135c53145cf8002204a2e4c21913d914ce0028840843b087429945c38f7e297a2dfc7bb14bd16f610885f68b7322fc53045b7917629820a8c6cb02a10b1e00082c68b6b22f45304133841e04ca205c215081516ce1068072805f082c01742f9800a0be20b4c21302d101a600180688573083c3524007800e0ae22d8c21d148516be0048a488b5b27ec53145ab8f82297a2d4ca0114c515de4fe8a6289b31364531453d841a16ea151c7bd14bd0a463dc8a5e84b7002429e40b7854602dc60e8c130d06305210fcbd50c362f5a05bc57705222ffc10f829117fe15dc05b825b17e22f64147853704ae09f4131854d04f62dac5418b6c843f2fac5f7821f04b502de5ea80b717ad169e68682891a15169652f87bb16121efa2d1c9270c1609d22d0c311062e07da063c0cb018e07da2ccc7cb0b9a191a03fc25500fd162e6498745192909be39e826e8b130c140c1874103fd161e47788f714dd160e4ed89bb163e26ca2a6c54d16fd0a461488c068a831504761457b8a823b022bbc2911811095e12b8baa8a6f14dc5dd457382ee05fc1394571807a00c4194456f812a0aac112456d904a23022b5ce9d13ba3a7a2b4cdad06c236ba2b3cce10f3a338a2b2cdfd11d637fa2b1c327014a0ca22b0c75303d607fc00281fc8abf348414e8d1e8abb33b46778ce119c6335455e8ccc8ab723c453745598fe61ee22abc6170f7115561978a810655154e17e83f309a90c7618e89168aa3239c4718a6e8a9f08c4115436b891605c4237429d8fee297a149c4d714c509fe364872e84cb04f414281a084c316742cf835084bf1bec37e81f884a7082c2b942518dee1bbc0fc424d911e222c0fc42239b5a0dac6d74221922a2c9448840f3924624a417d84928017088c2a78221049a09646218251052609fc005825304be09846118c13184a2f5413280f317ae30543108ba881e72ebc5e180f317ae30543268bb881e72f445df8bcf17ca2fdc0798c0a84ff09fc5ef829d02562fca149c29d02560a4c5fb8c0d001630922a7c53b18d9088e63f8c7d0a9e088c637454f84b230fc15b82c1054b14ec6354259854a153c1488c0d04b20a4c5fc454f98420a446038bff183e30545528c12852309645fa8bf304ca096e1278bda84b3093c13f8be0849f0a442a7855104b2096c2a6824e8aa3095c5d6454f8a6e2ef22a6cb7d0b3e2dea2a5cd2d000e34ba2a4cd69000a35aa2a3cd7710c635e22a2ce3107f238ca2a1ce9308fe3a522a0cebf09963af229fcedf043a3b8214acee700123ba2149c27f17ca0a5429b825f178109fe149853f04ae09fa29fc537177d14ee6308a5f0dfe318a29cc92714c114de5db8097177114d610881fc8a630b7c18882c68a5322542e285ba8a4f13242fc85fb03f1148e19081f882ab1ccc0c1815503fd14864b38b1712d1147e45b8a6086f707b453641838e5e060c399437186f60dc40fe451b8456089404681fd047a08ec536451989f6143c28bc0710a2302340fe450f828e1192286cdfd1bfe23e4530450794c627ec59389fe84e70df4139450580a6015c1014503936a2c2c4de450189ba298a27cc61709cf1fcc33744d585ae07f4022834481470e7405183a289a30fdc025834a8997283c2738a62899319cc0b084c58cfa07fa260ca0b140111c6238847514d912fe5368299046208a2259c171096304ec0e981a6895f08cc09d8208895b00fc07844ab90ae21740fc44a98832105c0fb44a787f20d52252ca61104a248c446849b9416119a24bca61117a2c5c45f41618ce60584337449385ae0ca2233c8b914c11196119822a80e30894114807108bb08d40fe44599ce6265473a4455861e0e7c229c8f5089723ec0ff444984062a2c103444585ba0ecc1cf444389ee1382220c5c50c850d1e451834687a70f4c3e78a5e887f212c0fc443d9d8a13f476344378d8a07e2213ca5f0f9e109a219c5ff123910ae39b8ae70e69109e52f86db0bfa1fcc3de4421993232b220fcce10472338a20dc67f0d020f1a207c947123910264608a60880f260c58c8986880b12441a84271891609c2201cea704323aa2200ce731cea266c4ce81fe87fb1f3c52f43ed9ba237921f4ce3d042a38fa1f3c9e1137d0f3e76483ce87cb103426b43df89160d3a1e9ca5f0bfa1b6c1a4421b84363b4a1e7c21b1da10f2e4c7898d14dd0f1e5138a1f14dd0ef63f98a5e877719d457386768733188c3158674872f289c3fc8a48872b)) (q (ReplayFast.packedGroup 6 0x2e13d800a85a730d409e8c3684af0b4c02082568f373b7414a479984b202da3c9c6110bb614f23c7c48708dd1e362c58c6e8f171af43a58736880b0b94202478983f2094430a478787f2250c1d346158c2a165412947859052173a0d6c1ad130d1e0e17283ef074d1dfe025877d806600ba340c675025e19ba33fc67f0d0229ba3bcc5cd08cd1c6e57684088b2707fc2c984c8872b19ec2eb867486cf176c1ca42e185c20b1a131c93514c106b60d68980849f378c6fa871a810b0d9c0fe4075810a01d2095c24f0256098a3b7cdb70ebb36346d0474d9926076c64a47479bfa0ee46ff474589f60b941ce8ad30751061e35f8987030e1cda3a1ce571ccd1d0641681fe8e7f0a94160473984fe1b24394473599261d4c64a45e3997233020cbc2591912327464f8c930a76065c2f182d3049d05966fe84531bfd057e0b2815f0b6905b6204816d08cd045e08b80068e630224056472d99261d2c64a472b8d92276c13f872982621cda38dc6870c1a1a2470e868b05961c6a393c09707391c9615c81f882ab37d4705407580ea16ca09ac11d020204d40aa47239a921c0c6a54721809a1a9238fc9db04fd1c6e3488e4f0e2e396c38cce6b1cf91c5e31085450436188c15283cf05811c564ef85ae8e27330466a45818b0207e22bcc57904a51c4633c8af10ce516162c2867d0c911c3e33d85d90ce917762ee853c8e17120423747098b221ccc0a986728e0f13ec0a7856e8e0b02ec05f81f68e07209c530470188ee00fc19346ff844e2aac11446eb83f21b6412946e98ac61a7c0d146e594c613dc14946e39416132c28046e193ca09fa2bec57d04a51b76119814504591b6637886ed03f11b5e0bb81f68dab0fc405a83d68da70a7404b866e8983089c222823303f90e061c080bb09811b4609c816b02651b3e37989e113651b3611a808d044d1a76063869c8d73298441286028d6f206c2e746b589ee13f42d646b39322264c0ff46b18ba216ea357c1d7007a0692116c22b152a08b2354c6e7139226fa2e0c81d0b811a9601980bf02de00ba0b9c17305211a8e20a841303ed1a860cf8aaf03411a7e0e981d703f91a761f883d68983024c03c84c08d370a1409c81a08d33298c50585768c57183c29e461b92522982306ce0d1be237546ee460394c2248c23345f994be1bc430f82908bef395473442c59c9638a416245f59c0638522f9cdd91be517c66ec8dec8bdf36cc6e4426784ce36722f6cd891b39152e6c48da28a8f152c2a345eb99ce33ea2b0cce71a0113fe27f8cd08abf32f46684543997a335a250c4a119590a7e14f8c8a8a8331cc645453f853e321229dcc73190914b6161861b1c090b0e161860d1bdd0b0e16186031bb50b0e15485f91b950aa613e85f71b6909f6133855f1b3d099e133827d05520b0c6a8426784ce362a13ec52d04fa17d4689452d8a5a17cc67e452d8a5a17c4674452d89fe17bc66944ff89fe17b465f44ff894217ac65744bf89ca138c25f44a1857614ec64d42bb853e0aec643429f854e0a7c63a43ff8e96078c2b0438b8dda083c36286ad07150ace4f486b682af0acc0ab42cf87fe0b3a040c3ff0101127e250849e884713fc211449d8a5a1272127c24f0c55098e1278c0304c6150c60d42a7849e0a9c29f8c048807100c2a0462588061892310c6210c491a5e7388e828d2b39c474046919cde3a02346ce511cc11a2e7288e5e8d13388416646879bf63842342cdf91c2119c66fd8e0e8ccf37e470746659ba2379a330cda91b7d197e6d58dbe8cbb36a46e0465b9b56370232ac2bf1b2915262a48d9684bb341c12e46519a120972327ccdf19e1193666e8cf08c97337c679463f996a3322319ccb71995002e0058ca68c5f002c652462b98060a9a127c62b049e2f72315cbd917e10a5676b829485833b5414a42b79dae3b6a152ced51db502de05b8c8e84f702dc646400b816e002c648425984f631da05bc62b054a0b0415b80b704b23102315c27b18f5189e13d8c78852b3b6414a421b9d96086a2a0cebb0a81189675c85408af73adc2bd46239d6a15ea201ce910805188674784028a9b3a342a645459d16153229bce870a6d0b3671782cc859738b416543e99c560fa42a28e3687d30fa4721461b9bd618366eb86039b8e17e66d885f79b36157e1338d86857f355c15f45499ab20afa15ecd5505790ad66a982b48a8f353c15442678586151c2a48d4d04ce357a2a4c5491ad9151e2a38d7a84bb346c12e42a19a2e0a82147cd15051d152e688827c858717d4161854b1a1e157c691454b8a9634c22faccf90be733942f8cccf0bdf32ec2f6ccab0bd7325c29dcc8305770a7c63842a79832098a14fc5430a760aec1538c39182e0a7a29dc53b18c9150e600853f97b22fb212bcb6d04ad0b4e5b58256852b0b4c14a853f1dc90a5614a8eec85a70b4c2a1853f1dc5150e14a8eea8807100c75285431d35100e2018eae8a9b153475185431d3115362018eac8a6f14dc75085431d2d14de2018eaa859b0b342a28e3a859b0fa472342cb8596151471c42cb87d23912162c2c50a8a38d2162c3e91c810afe15f82c504ce359a162c5491ae90afe2a38d82857b0af415f82671ac90afe2a48d72857b151c6c042b5856a0af41338d62857b15246b842b58a8e35fa154c2a9056a099c6b042b58a9235ba154c5471af9) (q (ReplayFast.packedGroup 6 0x92e2a48ad10d060dd4637805d027209d428288e11226218c4778cb9195215ac6598cc5122e0fe46cc8e53097a2a9c03088dd00b6006c0098dc51c26134c75984c71d0a213c42f8d850ad2297c67a88df0de601c422e88bb053a089c45282550d96125c5308dd504961f4c3e3894110ce154439b87510e920c3a125c24b197218fc32785a704ba195433083ed0e8e08446f4839f05ce0b94333868913b61a2c3ed8de11b9e36ec6d28d91057a0a846818ced19b2336c6668cc10d9232c44c28c9d0e6a1aca478c05d02720baa46fca5f0fda218437988ce8a93169c1258ca9197218fc1ba856b196633143278ad10d0631bc02e813904ea1414470891310c623bc3a68c9d1962330466d855d0ca2245c6cc8e53097a2a9c03088dd17ae006c0098dc51c26134c75984c711e22fac2a48ad111c2017409c84c711860bac105850511e6244a2a4cbff05d63754250820b02de150c6758d0505420af42a48569006e198467a83ed19fe0a3c15a8d931b4a1e846e788df1d0a115c47981a3036e01c2479ca5f10be1bcc3da855891e3017425e8aa700b6018403d88ba91df09645eb8c890a82320409582a717fe2fac175804b11db02c40b7877c8ad731bc2b582591942328c3a68c8119111f6e22c87da89430aec25084210e9a3202470c92714c109d6568850504ea249c53048df9bfa0fe44a18de90cce37543448de10d1611643ed48dd80a6015c10248d993b21aa246ace07118b1f6470c83e8915f297c00d8013054616fc14e8b11011201c229cc7cf115d0dd64628a5f00ba006c00984c7097a2a9c22e8539040a095403d805311820dd431688a491a31fbc467c7b50521230e00d8013118523163738a5e9187117404486fe80c3017c032820480b7016c03082049183191c5718648917f1b9c3e787b50f851f6e6fe8ec51bd20e7c6fa82e51c16398c3ed48bd80960d4a45dc01b0026117404680ac8f6b1dac3b481f88e63006c00c801308ba1cc234bce531cae39b434b862104361e6c1e786230f6a151245cc5051226249c53048b790b2251c48848b194be0a24457c2a3162216fa40bc8170b9d22b640e85ce915736b45668dae8beb17d4162405d80ba182c52f45059122298202ec4bd0a0a131c455805d040e0a2452f86f3114922ae25e82350405229e42f825e914b297c15185bf053a2c44114443f90a210fa26cca6309b22b3c2ea489f928e19ba44ec6fb1365225e4a38893924e2472444c1a9150a069a2d5ca5f05222bd42d5487b93b621ce12889b290e3298444885a290df37f43a3886b815607f2434ccd519d51de648d8af712211cf63bc8a608e630bdc398445d8466117235ec73d0d7a1cda433c9d313be154242dca6309ea136a30eca5f03f20e2430e829090af1acc4c3485586a22b0c1a74849945611923d3c88d0f4d21164468843924e244a420c13903550a3614683498692297a41fc1e503d229b241ec0910b6520ee1f08a6c8ae3158c2b881fc90731f5c72d4837812a0e8241ac177101d1f563ea87cf101d209e2e581fe8c3f187c30e81f88c07095430145e185ce1782410c5c5103a07e21d0c3a315860e821efc05107bd207e17382e51037262457f8982902b02541d1481385ae0caa408ca6102be16ea407c477100912361a78353091a0b9c4c0480d922e09d4253480b92ca2bf44b548098eda28b4501480780060ecc0fe4805807e0682249c2ff0925200e530881d14161022400c0a7015615523fbc8310b9d1fc61158a8f044d1fae09c828504011ade42586b68fd3218442f83888fcf1b6c1a447e19456280a2eec6110bb916b651685ac8fbf324c64a81e303d607f23eec3f7012a0e72262c67b098901de0d08077034519de3398aef0ced050e4958914821b1674339410b821604345364137826e050c09947db9c3a1a4416586210fae086c72d879b1cd60f3c73e85450c450d2630b83488f33084c0ff471b94c21c6c2db45e994be182c2d2456b85a61e62127c56b0bd2392412747178ad61c5a344c5e90d110b1672485e9058914de2b5853687d317a41f4462785a6189a2a3c7230a8d0ad639182b4857b1c8c15e46558e46195213dc2d304f509661698258853f095c169829e816f0b4c05b427d85a61c8c12b827c84cf095c169872304cd13fe169825709fd0b0e12b872305a60b0a154c25705a61c8c1548dc88a7f095c169853e89430b4c12b84a085770b4c12b82ba854f0b4c12b82a682570b4c12b812a8c7f002c31f4633801618ca310c56b0c41100e2b584028c4b15ac312454d8ad615322a2c56b0a891a36724868c8d17392434542cb8bd20b2a166c5e91c460b323ecce491c991f5e7248e4e8fa3053409942e385c60e723e6c7cb0f7d00a60d08029034d15662ac8a5e8bf717ec37b82528f93107c67647c59382271453744c9823a164426447c183fe1acc41589848f7f1fcc37987c28f7b16dc58a85b48f77224c44a81f88ef3249c3bc424b99c2092c67143b5875a0ed453647b993b626ea181c303061207da26eca6309ee1372341cc150d06304a3dbc6b312d11ed622c8e7c8f670ca43d8c35b06ba29b23d7c93f12391eae16b82db06a901f603e84668f4f248c48947a580f608d410447a394be0a8c2d5861307111e862b48dba8f3f086c31183cf0f351e764e389bc8c5f0b9c253400b85a618bc005874d1901) (ReplayFast.packedGroup 6 0x28664a38a1590b22452506c561051d27c6365872e90d72b1c19247a793b626fa086c84f0f4d018e4a3810c805b018c016886a93d70fd412d47a792461e9c26f850509ad264641289e8901722ac6cc4633995232cc319455d99b615723e4c4f3146e24fa3cdca611106249c2da4781999a33643e4477b807a0ca23bbca5f0fe60a8a177c59f0b3621520e3c9a91d0a063665c863f083e193412e86550cc20fb43338627016e32cc6628cd919da340c15087d91b4a36ec6e78de11bea382c3a482cd0d22188410d879b079e188c2a28e7d1cd6242446289c91c0e256c6f88cb11bba27ec4f88dcc830300f42494159838e06340c0815913d50ace4858901081109e641c8e6a830309e40c089db035909e60c681c713d6276c0d686c9031a283409382ef101604f43c082790eee0acc3bd45838de6160a4b5c99112d51b5e0bf86d6941b28340e3818d0e35283e2f58546941b2234530480b9322202a503c3ef140b0e9454a83a693ff117410449fd85be0d2a4fdccb9083e330443441c7833a071c40d49f5850a1e923cbc3f700a21e5a4f3c60b13cd27ce27b856e8f2f122c17f834a8577087c5ff868305750a9e10f82a68367330c66a8796831b06340d9881a93e333fc6db828f0eb9214e3ec8da4909b213442981f893df07dc4f6c09307391d864e3896a8ebf1d7c3b081f884870b5c12187b093d7298428f8b250b6d0a9e34182a693d32984491840893cf1f3c151482194c21c6c410849685731bec15c49df930a2c6c4c34933827a258a460c6490c8e23040208289034123d61ec89328f330ecc47a8798804b00e4012819e91e30b9427d87dc912f297c3e585a490e7297c3b185a486e336b41b88dae90cb0a3c6758cfe8ef31de443988a31102298209bc077026e00dc0fb43e98fae0fa4169872304ae14b470d428f8fae0a3a2a3c7d70a8d0a863eb82a08ca31f5c328425d8fae097213ec7d704f9099e3eb826685531f5c15447798a06251c45087790bfe247430d882f10c922062ff889690cb167423f80fb13c2220447885cf10ca16744f0888105fa0d8419747998f3207f24eec6f30fe61cca4eac2d5058d273e037806d034d01260658049005d21ce4f08872939b2244530404f87f21e1c02c886a8087010c027839c80b30e9c02c839c9397369c3d0432394c6223419149c3870a024403949b99bba37dc343824b0d22188410d879b079e188c2a28e7d1cd620e43a48e0b0c1a178e2b28de88acf33b42ae85670bc526de30d83dd12262234530457d8b2a15f23cbc41f19d50876272821c84471fec3648796810b36b46d7822301091f8650587e0935f186c491870086330c6453049ad80f603c2413c3890fc10c6641383188523297c3b682908e6301ec39849ab8b2a24c249aca6111ca24d23a0c8570d661afc3a089888f5308d43f888af0d961ea4397438d85ae0e324d2c6cb0fe1268e11b823114d9268610982d6933f1b2c113499d8466051c3f8476786aa2a1c1a847658eca1d9c0fc483b87c620ea4cdc6c70571260e42787a692ff276c22889ba92f708b411985168d1f02541f8839c842b1a3c10a47d79a1a0a2468540b78fae02dc4bb8c88816f02dc65049779926325455c8c8092eb37146e1889114c115f6303857c81570b641d380ab06a5104620887d092e7297c4b7c6f30b550a4652f87ed0dea0a422bcc8510af125b6427896993b6271c4df496782fe02c2307c60f0c2607e24b0c1d903aa29b246ec389140514f62e2853c80b7016c03088dd0159257664e858b12b731bc2a08c9d193e1d34640853a92ab298449485b49087093442149538a0a210c5304819946616ba385c819049a173a239c4730e15254609d81e3034d253e462894b9c0e38242b28de90be124fe36489db130124f60208252926f2234530493590461c6a499c3db14d91eee3dd88ac92631fec13f49258b9619ec32449219cf2153248fc6b312d5246e44c89431221091e670824719c50de642f886106f1193e4e489db06c9192e327864b19c2338c66c8abd19992466491888d12391ece006801104e60b7c346c3ef07391a2e5ff821f025511c623887b2859b0b3434642b5859a1a2a147c28f056909ee13d8ca08faf02dc651468d8fae1a32484c7d71cb90afe1f48e031c350af615e8723057e365a414c2bd1b251f6615e8d9087d30fa43ec42cb9c3e0b2a246c34509190b8620389871306279c173834a801f003c17048179052205a47bc0ed01c6218443d48f181fe12ac38185ce8f9b17f43e64197843e0b4c0cb487187de0fe4477477f86fe21c2264c113099102c6058877e91db298c50589fc9137012447645dd9136177235bc8a10d6d1ef63de8a608b83222c2e042778e0609da2a0c6270a8123be49385ff122d2386430885f03f1221651585a890cf031453647db9416298a3a4ce1d05951ab62ce872e8d13276c0c145fb83f2094436187590afd0b8635182e08b4f282c2d4457f8d5a0ae22b5c5950a9215f42bf83268a9316542fd44c7835a07fa25ec885106222b21bac7b1065d0d8e2ba825285d30fcc1eb4275924e0ba2125c6890d15017602e813d15a2141426384bd06ea2a9c02d88dd00c22384489854911e2092c0bf82110036004c42f8457136226b44d488df00e200dc22e88bb053a068c11382550d96125c530872f0e6e1484098874b06c5)))) (q (q (ReplayFast.packedGroup 6 0x282c404402b94be182c0598a1d0f76223401543bd93461fc2015c8810f7600ac22d845108c2118c22f89db06d6223437983bd108e0aa401783e904e604e43c586cb124e282c51d87f3132e1cbc2e585910b2a07fc1c488230f090fa623087bb08be00ac44680b308c6116c228846509fa28ac1de88470552276c35483ef06d61bcc244847307ae0f6c1ec89a307fa02543ee88370fe2028c11488a5066a1b2c14e829905120cac39b83b512a20fa21fec46308be116c230845106d61bcc3d389c1138a13f44ed8a3b14961fcc20d86790e5e025c4cf43e9807a07f21dec7bb0eea1dcc47040b38c161eec4468881016504ce0518070816702cc3dd8a0b111a1bcc3d389c513821dbc1bf87bb08c2116c228845f141627dc231878f02b202cc244847300560fa41f784f708860f5c1ec83fd07de118422d845108be0dac3dd8a0b13ee118c3c781590de625a4154888d13b60ef451d813314961c9c397476f9406249c48e87bf0f8e24ec1e343fd812a12fa1f4c46108b6114422f87bb08c61e3c4ed8a39105d02ce1bf846308be116c23084510f7600ac446848908e626c430583c50a620fbc1eb8861109e217c017838907b60f644d187bf058e110c1fe84e301661dbc106852903ee025c09c83e88edf2384107830d03ee04f404983e987d208a2361cd991b0a15a43b7457f8dde1b0c2bf47bb94c60dfc22d845f09ae13dc531479f8a7e15aa3c6c30f0b96125a3a9c24b0d2100ae52f802b0c021bcc2ac47418e8e07f4391cdfd076637fa2c9c8870fc115ae210878d043d13364a685ae87cf220c3cf43bf823a048c2034367872a164a1b1ce7d1cce2484287433f9bfa37fc3a3880702c9098e0898121080d057e2e2836682a720942334133898a16542b585490cf2098c2ba815f03fd00ae0158a5e8197208c4b5402b867e032c54e86f302a61dd43b687630ee61804228846102660efc015884d108d04ce19f8a9d02a6121c300845b08a2118423183630a62031c09c81330d96050444680950de6282c4ed83c50d1e20dc05182e7066a26141f387750ee623821f3c969137e0cac4ac803d07ce1c6a18cc935063100ae49b832f00560cd41ac845d0e821334261831b0fe204e40a082070e460b5a3a0c46509fa28ac3f8809504e622941cf813902820a2416b805f04111c8e14488ae87cf0ee40fe43c589fa13dc23243638eea1dcc4ed88e1097a0e241b18a391456282c3a0830f0b961e6a1b1c58d06c50cfe0a9833f126e276c0a9848b0de628ec3f98773141618042288461077e0dfc2328a27137225a44df856b05520c9c4e289c10712010420d87bb103a205c2ef897d0e361f1c397858714990cfe230815308a2180419f888d07890cfe37987750ee60cfc255875307ce1c8c1954a4d8b2207fa4dcc3bf13b61bcc51d87f30eea1dcc505845b08a2118423189a9109a0c9c197801f04e604e409986cb02821cbc16b85910b2a08441c481ff103a25aa1e2c9db02a6122c3798a3b13720fbc23184610fe6180422883c502a61dd43b988e0878b25a41548a4b0e5e1c9c1e2856a8e4f1dcc1c487bb102e0b9c4be84c508ca19e427b872694971dcc2cf85910b2a0e243dd881705ce13140ff83530422172c16b813b124e230251dc7f31416264c0c182710b2a06141c4881d12c926e60a987750ee6121c505860108a211844ed8a2b14720564470882f910e1bcc3ba8773141612f41c485950ad60d8c13183188ea71dcc3ba84ab071220bc3dd474b8e961d4c0ff4411827210424ccc4c509921644578867890572384360c9431239163e2c7836384be0d8c0fc44078d662624203882b0d8207fa3c5c13902651cce1bf82928c93084416b412d825e1924096814b0e65054e22f845b0f1504be09781530e65265e46081b109891e2e531837f0dc91af63c586bd034d220642c88808ea30b5c19a80588b931d442e446538916194c26286570d1125d66fe83af1bfd219e4cb899914dd1f5e51d81f88e7b207439e40b391ea29b419780b307ad00be01b802f067a0caa391c59b1279039607287008c47188c1e7452d864e0cac05c8866894312243d8443d9106250c47743e98132069a163c2890b7d010e163804303ed071e4ba8ca9087a071a0c6c43d12ea32a40c642d3887a26e210fcca9043e1282162c9751952087c1f4425792ea087c65487d7058a1c8c12b82d30a5a385234bc43d0d2d093e21e824e8e2f10f438b45ef92ea17ba332c9750cc90fb64ba83ec853f087c14f4267843e32a413344ff843e32a427f42c392ea32a410f87d7058514fe10f853e8257087c09544219952108231fcca90c7d002e654800b196a332a10dc43d04350f3e21e83ce949325d46e64a47995232ca522cca91961290e4ba8dce9483268c536809903ce08ac51fc6cb0e6d077e3d883590132077c28b484793b6271c37989be8e3b010438e81a087cf1bcc4e3884707cd28f612f89be8f3f21643cf4a3b8d8e260221bc43713bd28e635f899313bd0dd647a83748f5f249c3058912809300dc024479f924e182c3d746d38c161f0a154c3dd0e0109f66548975043e09f42f7880b0551143e21e86250f3d051e0a382330a1e1b4c1134a3582fa258a517c43d1ca617cc70687491072253c34b4a298b221d4c4ee4a23827a2592510c47f0345201623f89c910092876531888d0d31) (ReplayFast.packedGroup 6 0x297c4ed86f3136502ae27b828708fe11f454289bd13762164430885f114e02ac27f832d050217140ea829704621b7428b86ff000e049404b86470f5a14f2143c4f705fa2a2424a84850c160dfc1f789270d5e071425881d3028a04ec36e823305120a0414381a5053a05a415185c306ea010406686fb0dfa108c1cb83a70712238426344ff89ee108c11b83890dfe025c29444c785ce22b20e2c4c7038a1b340fe88810155131e28b888101550cb617e88f50f620cb2211c4eb09c614021bac2fd06e90c2e5808a3303e10876143821c83bb297c305806b06fe0fbc73189db1d0a320437989b306162164427886110be15a446f8ccd09ee11644dd847f03ba02543ee80a305ce0cd4195803d00e2117414e87f1114a1b2c14487370e5e26144e78131098d077667a8d851b32182c5f582a712b629145ff86830836179c4fd838919fe108c0ee44c78a6a1aca211c28f065f1b0c52442e1865e2a1419641f1938a1f141e58a25130d063e275805880d7276c37c8a5f1366213c42f8861061601ac440837f07de26ec23f818f09ee07c454481c1037a02ac36e86cd12f60b5c01e832a83e32fac153895b148a01ac3418c6f17fe087c4ed83ef14be1be44d9886110be063c66681b3109e15a46c288811b32398c7428c8119ea179c67f8389051e1b0c524845903b9063e2ff86f90fde1ed40b9818e83bb37a46378259016e291c153895b148a331c10f8cc30aba340c15081b319fe0a3c4148da51b76290c6f18df50c1a18cc3258651057a196c3328687083e3acc7298dd5056a37743488df10e2e39f473588390596381c4a587470e4617bc3ef85ed09fe283a0c7c9bb0bfe0dfc36489310ff61cdc09881dd1366241c2bc87fb072a2714359818e8323061c263418f8d92261c4c28a37144a0b9c1ce867f012e0eea035c1c30df2276c4dd847f14be26cc427885f10c20c2c1bf83ef00d6241c42f88610616182c37c89270f6a1fb4017857903e20dfc364872f0b3e1cdc0ee873907de158435982e1130a28dc173868e80d713dc04a80a30d1e1ecc19a832b007a00dc22e80710fe20a7403585ab031e0e240c884230dc9161e34888390e321c5a211c423083915e651987148ad7256420445618b96125c0bc85870312191a298c825141605b2246cddf1be237544a542838506068a239c60f03f2165c129446594162022145c28b07c60872230c58d0af1110e491884f1239106e3f98559161a0a8a133c2670ad217ba1fec4ed09c617521f4c5ed0bdd0efe1ee8326875b138c2728a6c81bf0a145318805141616a4456881d12e2288a06ec0df01ba0c9a1c5c7f50b5d0c3642c89be84af095c1618de90aca17d2179c6dd0a2d09be47088448223022c08883ad0159098e1c487be827f0dfc1ee86d481df098c09f40e584de07fc2c88588809f29bc3f286d280870dfc17940358ebe225a017c7ed0f8500ae1bf8952803f007c3058a5e803f297c077802b108a26a4505845f08b611842288927111a032c1b5885f10c226c448b898313b60e2401780e5003e0efc1c5401f805603bc446884510c2217c1c4869908c6117c22d846108a2249c505882713620b1c46e84fd1352032c1b5891707f2260c4ed80e5077e2384107830d027a1aac0d08029003e0bac298804303ee0b6401a89fe805f00ac077888d108a218442f83890d32118c22d846108a2249c50589b1058e260c01785bf0f9e0fa401580ef108a218442f838908c6223434c89b108be16fc3e7846108a2260c493802f1416237427e845b104e26a4065836b122e276c1df87d5007e155434d813b05d60cd41af804e87d32384107830d05d604f43538531101e07dc2f28255132d0e2e1c588e0877f171429487f30cc61ac4096868903fd03be077889108b6117c37240f98c921232077c0ef01f200ac493845b08a21184231845f13b6297c30587af136226a4430884f10be0dac3da802f058e1fb439c84d90996032c1f440ef88b6117c1c3846308be116c2308451005603e45318a5f0f5e213c0178489135226c43058927122e13dc26c855b09961394271820f0272032c47086530b8a230414285550e0203bc1af81df108109c658083be81f303e4448845b08be1b9207cc0f914bd06160ff86b3030a148207cc0f900561ebc430885f0f6a298c27b827087d3117c22d84d90996114423189db0ab6083c09c88e10d7a20440ff40f988b6117c07c88910dc903e652f845f08b61184228836b07d21804531802b124e276c37980f9122d03f6640879e81f319b407e80f90cd61cbc27b86cb04490fa653184f707d2297c138c46308be116c23084510056249c300836b13b61ebc3df86f30fe626a4427891705121f4c3e787c701ca24ec4a483cb0baa1484265813d019606840d38041145224940ff874b04e10fa652f802b087a117c22d8dd50d16189c05b8a470c6637a43418bff199a3acc7098e5308a2118423185a30f5e3664430884f10be0dac3c78d8501ca1d7c6408e630ad22fac65c8c8908b214fc20f8cc512ba15ac3268cd9148a157c0d98ced0ac23414328828f054219544148d8d0d8619844e58a4907da290c6f18ddd1bea37c4343860d04961d2434888391cd639f4287854d1cf2399c72b88c51c1217c42f785ed0a8e33d42f5402b8f762234015413f877e0d9a059c13f0c8d00ae3dd802b14be)) (q (ReplayFast.packedGroup 6 0x186428881cb0416034401f849d08fe069419381b5035e075434f861b07c614b412484df045a217c4d388d0893b297c4ed86f313750326068803f13b61bcc3dc89b308fe218c0d283bf064e03241f18499093a14ac292451187f20ce448b861b05c1143e30288428a1b1d6c3c9450781220e720afc76b02bd13fe0a4856e89a707cc28044a389c60edc24b82550b9a080e1018aa70409112e2108cc288071bfc051845c879f23d417043cd8fe61ab21e3c4210abd0e5e6fe8dff0e8e0b1a1bcc0cb03090c2e6c78da0858f23ec3cc424f8b9623ec24b422f84a2148a0e2c9f1044d06ce2af8a0e831b36846f881539b6e29246ee40cd9416054a05ec8250ec101fe39c819080d701ac52f85a30f5e218c493860b122e0fe40c68a89109e072c03f84f713b608bc05e86f9038206f44dd897b08fe077205ec06b14be168c3d7807f031a249c3058917045e116427b886307f203347098e63036601ac52f85a30f5e213c2b48d991b0a01fc0c689270c16245c67a8c6f04b202dc5238beb054e256c5228cc7045e1e0468182a10fb236946dd8a43199a116427b886307f2033454481cb092a121420f8e131cc63a1409d8e530d0602f4729884f0ad236646c28c6f04b202dc3198a4717d60a9c4ad8a45198e192c67a825d0caa198411787811a060a843ec8da51b76290c3328ccd08b22a241fc885f10c2182c27b89271cc63a14127813b027a217c43088630c16276c50584d30712071400186af08fe26ec3db86b1114d093e75983cd14921b0c1478cff13f61f2c2cc875f0cae170a05ec24f0556230c04a851705ae08a4357803d05c201a4118823708fa02f20d9c8890512182c49381b30cb219b432382a30b8a229a0d9c683109e222414485691b3236146378259016e18cc5238beb054e256c5228cc70c9633d412e86550cc21e0468182a10fb236946dd8a430cca333442f88610c163a145ff821f036633fc14786c3149216941c48eb31ca60f32127c5691b3236146378259016e18cc5238beb054e256c5228cc70c9633d412e86550cc219946f48bff043e06cc67f828f0d8629246f1824f1bea3acc343860d04961d2434888391cd639f42a2840304361cfc1e7857b0a6e39e47338e57118a12342f785ed0a8e17ac2af8cb90f9621ca143c6af046208dc08a847d14d903360da80cc845f217c30588de805b0d4c016839e83970b641ac8352819b2a240eb81af03a6072c117808d05ae03340fe4263992632543ef82110e95091e04981f6831b276c0c6884f0f390636035807f14be168c3d7886313b61bcc4dd847f03ba15a442f8d99124e182c48b88f71b0a384c5f582a71cc611644e289c1031a1bcc4dd885f11ee249c36487ed0f6a1b4c39c87c7048e24ec1854247930e06444ac895702d9063666682471baa33d401a818d19ea1bcc6f48289058e0a8c1c487e50fea3acc28681c6831b375427b8ccd0de6182c4938de9031a37f46ff87470e461d041c888fb0f3212bc0388255094506365f582a71382271422c8e631d0a06341318eb2848f15a46cc8d8518de096405b8633148e2fac153895b148a331c32587810ca2195433084f71382271422c83f90de6320429d89271cc637a4742844b048e04ec729874106ea37541bc83ed1a0a199c150824b0fb21a446d28dbb148637846fa8e0b0e92098c14342478ad236646c28c6f04b202dc3198a4717d60a9c4ad8a45198e192c3c086510caa198466689c1138a11643058c810a76249c7318e8519ea340c15087d91b4a36ec5218665072e08cc1238cff051e1b0c5248035095e081c12a84cb092e394c0e883cd1d660e242d283c711b90e5e27b89271ca60e5a263ca5f0fda25ba251c29d02590a1e41c8eb3050d112e144834884c7282c46e860b1276098c1e3c7c7078d0de666689fb14360de21cbc8711bd21d041ba86670ea60e5a1e6cde91bc60c8a1cbc7411bd237546f08df51c161d2441c8e6b1cfa1514201850f04363acc15b8a0b052a0de41e78cff0af60a3c29b86c31cf229247338ddd1cae37c446a4379999a06cc4fd84210b9a1cb439a84970362112a1bac3a707460b64288432d99fe0a3a17cc1fd05ae0be2123c019003a091c3ef8ceb0842330c66a419b833604ec3a8832a83bb00f41af832a80ff01ac493807f109e137a03fca6300d601fc3d7886110be0e24476407f9b0a3ac4709892718de096405b8633148e2fac153895b148a331c3258e631bd23a1467b825d0caa137c42c886110be07746cc807f199a1e042b489fb1a06394c3308cff0542116414787d91b1a1b0c4e58a491486378c33283239bea1a1c306824b0e921a4441c82879cd639f42a2850e83bb298c51683790a0d072e11a845d05ae033616c8352810311fc4dd407f94c61d94191406b93b6297c035884f0de626ca035ca5f00d603441e683c307920f44066850b05c201fc17080c50c1603441af835b06b2276c0e781cb0de626cc42f88df03b901fe27b86f30c16276c062833506b612641ce80591346128c04982d701020d2420d813b051201fc10441dd89ee146a092c8590ef101ae0358a5f019b298c4ed86f311ee26cc42f838911d901ae4ed806b109e1e7205ec0bd14d9021e1da8087074902ae27580cd074d01ae17e81dd151212542428a5f0c1601ac1bf83ef124e276c0558a5f024a182c42f88de824b) (q (ReplayFast.packedGroup 6 0x255c2b543e988fe25fa1edc85f09790efe22c82d2875b23244658980873320b441185328723256c522436d9b7229221a1c7ed0b5500be379802e86830b5c170433d8996119a19cc5910cf10cd61fb8136866703dc287432b907e07f2192c1d700d10bee4e389ba839f073c2a342c7835204f44b1428f824e047409187c0850721644d942698fde155a10ec1d50505077e2a38263039f0f1c2f541af9b0a36642b483e8816702cc321419b89d60cc20cbcda100d50656491884f122505366fe8dff075e0edc536413594c613cc39940d98d160a9c0588bea81ab073c640400f93b6003c427879c819f0a5c2a740b99a060a82033ce73132a39d2007c00f14be276c0338a6310be21841c4869880cf1bcc4d940358eae1f2c2e1402d87720b1a007c02d0922003a011c50b07b60872010c7b50fde16aa007c26913b600b452f86f31366218c007837f09e60b941f781dd0f060e7402c80970d1e1fcc37985fd05462404483868107320b1c24b400f93b600b41348a5f0de626cc42c8d990ad2361406a886310e233d40ca8ccd18de096405b8633083e193412e86550cc20b9427980d901720774247848310c2217c7098c811bd2291c742860b124e00d448b8cb9198a33646768d0305421f646d28dbb148619940078d990ad2361467a8ccd18de096405b8633083e193412e86550cc2291c01a8cb9198a33646768d0305421f646d28dbb1486199443881dd091e0b946408c8909e6008401181cb08ba146414e85ab05460e241448eb31baa378403381af14921b0c1478cff13f6291464e895b0fbe1a2c33587a880cf0cac19381dd0526066c1d380cf033e128c0ef400f801e083c033814d11c21b343bb85c50fa61f1c09a8dd5092e37842608df5012e02541c886870a7a2ffc6fe8389032e382c7598a450e9227ec1668cff051e1b0c5248ddd1be2381c46289090d2d04d627986cd03ba0b9437983a70fe61874198893b1292125c27284e3075e0ecc47c82c7134629040fe87c514de04d40b484470b9106be7298de91bea1a1c6ee860d1be21d2416688390d2e10ec46282271c0e0e446fe419590c2217c37987b50bcd02e6431885903ba123c24182e50de613cc2178429035e036436686a30042008c193832b039602e416b845d0a3204ec0b481950132185c20d83ad040d06be430885f0de6045a06ac9db005a09a452f86f313660bec06a41178fda0c9206ac8630de6217c4308483091e0354430885f0de61ed42f340d5822e077417284f30c1621c401a80d9035e00dc19581a506b2146414e80990b560a8c1c4828901aa023402c805d073e175427283b485f7276c016826914be1bcc17d89b2864b1ed42d54301807e0efa17cc85f05f10bee2098415085e10b443186f309e60bec430885f0de61fb43da85aa85f71b3430588710eee036414481f7006e0cac03b82d6828f26740a342f9921e237a17ac25f13750b8e27981f705d60b8a134c47f14be276c37989ba838f327452240c5818a0c9a0d7c6a3022e06ba0dac27313dd06be17d800e831f138c2704137870a141a08bc1390fa1037e3a48e071072231434b40dd87fe325206cc38513d90356007800d006e04dc40940c98b8e1432007c2eb001e07da035cdb7149100b60168a5f00d6276c53180c90df226cc42f886107122872064ca6311da1dd43b988e1137a26cc06f825e818b0ccc19240ab8ba616ea016c02d14be1b3c42c802c810f09a4359408386da268a016c02d14be276c42786f31365019602b8065074100b64ed80c90df2031406486f9010e01ac01f8a5f050a276c4d989bb08fe0a2c1958339005a12540e08aaf02d605bc0cf82eb0276066c16b84eb0486045c3d8402d807e11fc195833906b20cf419a83270c36077437c8285005a1be40c98082805b067c09d82d700f613dc22e808d005a02b41dc83490c76125a041c03f08fe0cac1ac81dd10be218406c845d1baa0efc709828b01062b3c06e84e303be03540c7408399ea11fc1958339066a218442f85691b0a36647318de913b613dc3ee80590d160b5c30b85591452084c04188f308360e240b28e730155063e4bd806f0a2d0376224875f0bcd03663f687b50b550326043806b007e297c73189db0192125424280d910c60ccc18089bd08fe1a6c0d2828b064a0bac17d81b5035e07541f082f514da119421140d980d6398c52f80c9092a276c06c851b08fe1bcc4dd40d994be01ac0438e63019212145448495007e1a943be86190a22072c0c7847f034a0a2c19380dd03aa1a7c06c83b51175063e52f89db0de626ea064c9db0de60314379803f050a37a44ed89bb136611fc03b81a503ba0cac43782d7066a0844064803f08fe0efc709885f0de615a46c28d9913b6082c058868b0c2e28a46ea8cf50836179c4798401071202aa064c69b06720bac27b8058818b218c4d940ab999a3acc0e3408780d600fc4ed80d1010e1be44d989bb10c611fc1df832706560f8c06285250a5e127c0e18498810f0344035803f14be0a144ed80c9090a1274291886306820ccc1a189bd08fe12c434d81a50d5e0c9417582fb03aa0f8c1f08a6d010e063c05583b105f1148e03580d114be032424e851b08fe297c4ed86f31375146e01f869b034a0c9c19582eb07c60f8419a83590672063e34f818f12c11276180806b14be032454486a50efa) (ReplayFast.packedGroup 6 0x1b4e27b87dc8747276c4dd405f80be014c1d1456799821e0466d85668287213c0a146c38d961b2411246c18b3e167413646bd89f60ea2255c4ab08e51aee172805886871b641a146b194c622342bb44f9812e025427c46ad83ae00e416344c1898239ca1a6c34d15960d4a2d9ca610b66095449384968b5b298c3b685ac885b24ac44c842c836732e4666841f0365154e0098015002e154a355c6d708ee11ba30ec6dd0cda1872353c1af0be11a9644186c0842f085c102435785ce21dc1a5404d809a0d5a34bc3890aed19b61ac866c8afb22342be466787da199a349c4a90dc909261f7837f04910a2e284828a89db13b411b822884830d641af82408d170ac412d466f85e207fa156c96703ed0916156864284830914120466d85b20d52332c8e10d51198e5318763142215da02dc45d00b607f232cc047069d047e08c811f03f9195e30b8943087e246232aca63110e21222d3c5a714c508ee11d87b084931c141ee83d6848b092412281fc8ca712a4237465191c2247202dc07b00b5192642c88d88c8f167c42a464589ee0cc2043c98d131e021a321c4f113d5029605080a5094d11d6660886906590dae23b836a851711d414546338a82162c0e3406580ca01ec083808b00c202b230ec5170c33011c303c35f10a918161f783d68c03271c51e44398872398a2f7cceb054117ae23f89bc83e707cc198419b89c6066a2f4c989160226122f2c88b111e097c4d940358bfa00d22eac88b111e097c14143678fde0d9a2e9c6b312c911967298de91bea1a1c23240c59b7614f200fc01f018917360e988888b930a1440741df860e04fa093c8c5023b077c7038127023a05922e3c90b1116223c12889b281bf394c29a8df50d0a092c06f41979b3215a40cb41df9c0e252c39181df0bdd0a562ce889e831b36340c6421b84360a522ddc6170885138627b82eb09c115e61bf85788b5f176c33745ab85ce20cc347457987e215e224fc113093d0cae1d9832a881f185c20745a59c0e0b2a219c7f3086516664148da48b2f00e40d2458f9c120b2a2c4c41909520bac41e43af803e0eba13fc7ed0de2165413f45878db21c92058c0b1015e07da2bfc9491031042e272810a833b06740ff457d94162022208c177082115ee04b83a48af313dc40a456f8996282c26c43cf89ee13fa160c6d903f2166c3f6827e85530c1c15442a584620f3a0d6c6c903590a3e15282c084e309c4147446584961834232456b94be1d8c3e585e882670aac04a83f10265158601b84a88abb1714233412f825e0ce221cc4390862135a2abc12b0a7513a66dd853489b70dfc26d410b89c6042a1d7c3af13b6297c37989b30c1615643b9877511c10f3e11b8083079d0ebe1d7843101890ebe1d780c5011204d215cc7690d4e1aec15c44db89e6135a1d7c43d001d0cae1dc83af0655022622f8088885f17cc4a74399808a01a2191c53706450dce6fb8e0a86c3324c0f38c948113022452f89db109e1bcc4d942f99286185c48b424389d2138c26d408393460dcc0414241848609043d8408994be003c1f3855705f2031452f800f13b61bcc4d9886110be241c04486f30712179a044c0d105fa0f0c170835f0a16120c041835906c20d6c30584f501121fcc38784c908760e6436689a08113120c27a899d0fe2154c2178089097e216a17cca5f0aae276c37982f91365155e21e800e81bb037464941df83be17b206fcddd01bd153e30380e30b1d151e42580ff0e150cce0718332857b194415e425d84ba0af22a1c6510ca90ade12e86548437086c15b42a584360a9229eca430cc914de5218de28a6b290c6f0427b84f6291a05bc0b7148d0a8668282a08a67327c52240f394c20844079816c822f045c52f40218042297a298c8e10f1112b614484ac8a1f1bf428740cd819a2982297c7fd0af109a61348a5e8847108c5314035806a297a20dc41b14bd14b62988a6087fb0ff4531452b88fe1c72294c6f10af9149642f88de8193223c064402388fa008a291c7590afd08564978214815f02bc4e1448d891a298228dc3ff1315144646285f31c0d143e2cd850d8fda1c7a283c5910ce5023e03c808e818b297c2c180c48983219c73a417b93be05ec29043098aa216e2024c309009105be0b7816b03ed037e7058df101bd12f66d28dba809305bc02444378fa61f1c1e5412d90b226ca062c12d007e03140dd81c314be1bcc4ed81a508fe26ea096ca5f0de6276c4d98a5f0c1604b425e4057844a015c115412d93b6003c51c80c50376070c52f86f31202217c43089bb120e0fa44e089c5034a01041c5812d086d0e2e518838a897b276c0078a39018a06ec0e18a5f0de6217c43089bb124e182c1f489c1138a245c4a081a5008210dc096c30f0aa21f1c3498644818b297c305812d14be1bcc1f4803f018a0f7400789291286245a096ca5f0c1604b2258cceb1419020e041845c886f125c1ff85c5086d04b64ed8a5f0de6249c47b89b309621fcc09644b193b6297c37989b31376003c51c830f124e125c1ff85c513be1b144704399861e1acc1cc81fe89470e242c9412d90be04b42e288e1045e1b14394449f823a266224ec9c7104a258a24cc4f705e5123e302860903f1110e4a1844288cb1d247318e5308b2161a223c4210a8510ce2ca872e885b213c4a184328853249c2ff882a87ff))))) (q (q (q (ReplayFast.packedGroup 6 0x247433483810b6a147c00082ad0dae04e440745b58eea18aa2a4c88d14c1147e52f883f0e01139e04584e711462284485887a89cf022c27389070fea297a273c391054e2fac31e84550c52190448e885f09cd041e08389ac88ab1bdc430861483df1ee423341e1807e11dc1ee83070ac5029e053800f14c1022e0458a6307220a9c5f586290c821e24489885f10c2139a0c4ca5f07121c020b5c2df03dd022e1c882a717d604ac5ff80af03c2096404581c719123204530839114be276c1538beb0c7a18a40958bff0f9e1bcc0b5854910860624107859686231b5c3b041ef86220d2a0b5c2a717d604ac5ff8863113607dc0b5882683c322b41c8812b0e7e2ffa0c4c549113a210a045c8ad072232540c48c9314c20a9c5f586290c6a190431d812b17fe1cb439a875509ee0fdc03289cd122e2524334893b0116006c16c80dd012a11542da85bd03de0784537408b992a324c3aa818914c2190431d82630ea606c2032c12b17fe019416c86d280cb0a240958bff054e2fac31d864109ee1f7c13180650f96297a032ca611046022c03283a109960ee428f487790ee297a456c43d14c1162e640858b10e50cc617e813e825b140456c833081db03b4071812c914b07c44df40fd81fa157a404c195111e222c404489f9b0a0c8a209c2ff0c310bb63e387d314dd004637989db137d0036008800d14c6104c176465f8de625b232dc65b0cbe202c6d2473f87ee025416f873e912f0a9c29d45b98e0616e2449cc8110e52226285851514d9201e01188068103276c379808090ef1bcc2f341db83b61cea43ac2e70bd10e9e44188928143028405383a690e732240e345af8c1e16bc0fc487191c21fd23f3c7e714bd212600d801d1091137e448837f09bd071637f81c490df11ac2ad45ab86fe16aa122c515048905d653689950675058e0b1817507751af612a84a4861b276418642dd85ba0ec435e486b8b6e1ef43dc486994c2220c204428393c20a0a433ccd919d9140e4278502844b276c4c341c983920892426c3ef0cd921261f78696908f26a411048418b3e218c17283ef092221d41a5483f8ee61baa41eca610c36223448b415f911e057a33bc67f0ced20de110892710c2093448b482f939a20ba1cac39510671acc2f443239b1a272c6d3865b0a7a3a1422c8a610646065c2eac9d90baa22023cec84f0f3920be4778a6086d327241b44601909e180240ac88d102920b61fa8a6c905708440b082d70c8d209e3d58760902b249c48b450790c60bfc4d943e587ca298a043c6b3010e141a021c04314c51b4601f847f0da11eae23f8477137519964ed86648da321ac40a402f8f6a00ba0a4c1490da1196616b84910cb21eaa096c25f0259202612f8808903711fc4e486ae902b11fc01f83268b6327143e9892d141216c2409c9d3138226ea042cd99010a198225ecd99010a12f2408c8590d9d202642789c713691fe63f9849e899b28c43fc89d70999201e4b08888900b276c51c412d93b204b23fec06f03551a5e17e86968feb1bcc3f0c9db13651d4642c875084a72184129478f881a1e3a3eac097012a1f463f9861705291f1635989648f8711dc0e981a4853739ac14d47c1911a23b23ddc7ed119d0f9627983e48f731c0c154465d916e1edc6cc865c8f6f22dc0ca8d991b0a214a3c7c47705fe1e3a3d6c41906351eae3d581fc8f53145c4e7897a87530b941fb83a88f4f1bcc1d1479f8dbe0e8a2cec59d13ca0c8209aca63081a147409a437587de0dd23ccc34714c51e4e27b83748a8f0b9c2a3476585ca1d923c4c88d14c11e164aa8703064d1de62ff894307751bae0fc85950dd509ee13d8c93016e09646378ab719291c6646187188eb7229c3ad458781d2161a124c2fd049110a644184288957097c25543438686297a221c8830885153e076854e8c8b1914531419b8336298a1b5c2ff06d517ae23b85ea8aff1fe42bf44db89b6298a1c5c9e30715090e1218a628eef264453047299402298a390c8a30e510d5e1fc83568c670c543904317862e259a2a3c0ed0a8d0e4631983908ee32214531476f802e004c3ef4767803a00643ef476589f60e7a3b0c03f0d351d6e37e825f0df6093445640099292275c004402786aa009c1a547598d6607fc416881a89371c0c24d8a608eaf252c16547539426285c537469785ae16ea309c69714c516ee1a98a8906a90b2616489d489cf297c3f9838912e50a6e729829a82d308cc0e981688537395c14d43638b2a184c273429b9cc611641b1410f910616ea01ac03514bd001e14d810f000d1d4630b894704411d2e3b184ae8e7f004400682eb09ee0e72253c3f9094e2a241a9473387f20fc448a4503938e140a37ac6f514bd1ca63b887928e17267438547278e4a006402d472588ba07f4224806d0fe11c7670488c48e330bfc15587188e170bfc24384d5002e1c2a38cc44105ae0f7a38bc99d09a90dde36b8028810708cc041436f808a0d3a041c23501060dbc1bb81fc8e2b04ec119820705122292385c99d03fa0b5c16d87668b43297c28e86170e16168452f87750ee62382385c84514c1060623b8013002a06022d0ca5f0de6179a018c0310699165e05782ac876f165c0fe432b876e0caa156c5a105591ab623c86ac8e03297c36c85e68b0f1b142c346f9850a117402d813b08911b5609c8241040d) (ReplayFast.packedGroup 6 0x40c14c82af0f622152093c2cf04ed045648585e4820b10d41a540e794c613d453083f1012a0dfc021813505fa00343718415018e1bcc14188f105ca1d1444185b30e361a8c38183af09a102266ea8ccd0066297c3e589fb1c26298c67a832d14c214742ea808b17d60a9c31380b7198e1e0415088291b3236943d085350016192c15e865b07da0f541e483d10fa61f1c57a87cf012a022408a82ab09da039a044ca6315a2147453085d519ea0f541e483c307a214544938dd518de19140cd84cb024e250c2668883123a21844ed80e70fe61bcc40987a70aa20acc1ff88210e061b141908089020a277a093ca6308b213dc04a8e851bd2028c6fa86870cbe23c47318de914c6394c27b80951d660cbc6ee860d1be20ad434886210436188c2a28e7d1cd620e41658e07091a1d1c4ba81af0fbe12fc0d9847b06ba1084194853b007a04cc6404115897614743e584f7012a0f241e183d10a1614545308af50f9e0a243f986f30fea276c2c180810e2a242c08a80890862027c08e81cb024e081c1138277027205440ab82d0824f1174120877a823b167c08186c30e5d045627b80950cda04542cf80450239045627b809510aa01f416b808306b60d74366806104521b2c2bc82990229047622e81c4822b05d44ef41058b3e01f2073c4f7012a0aac02886ff020a18740e5823108ba04542428888817b022c5f582a70c4e02dc0058033198e192c3c08ccd14be1f2c4fd82a1057a33d419688290cb61f3c6378af5017a039c08e8a5f0ea2298208ecd991b4a1e8429e808f9b32384c67a8a63083e32e46668eb30286361419785690a6e29846ea843d1bba37a46fb8df109ee0fdc30686871ca61c643a48459056a20e4640808f0a76049a073caf5063e14145308927122d02f60458beb054e297c3e587c70fa61f3c6378627016e002c0198cc70c961e0466689fb05420af467a832d1052384c4a389491276250c5318e530cb636646d287a10a7a375429a8de91bea1a1c1258a6109ee0fe420f8cb915ea3acc260843701ce213c05e88b90dc5039e6c2832f0ad21c646ee860d190237c43a4853b023a20e4462878f011f398c348829a8117022c314864114c628641988a630c5219040458a190a3a21643678a5e811733d4666803314be1f2c4fd832d0f9e31bc12c80b7198e1e0405c8829083e32e431f864d057a18a4320808b011e039c21e8a6081cf298c07a8e6314c61cfc6f4803f01ce115c236869b0b2d039e073884f0fe9039e7098d851d66394c191408f94be022c67a8ccd00661f2c4fd832d083e32e431f864d0f9e31bc12c80b7198e1e0405c82bd1052384c32d8d991b4a1e8429e8a630c52190431d8eb301ce298c18b818b09521064175808e83171b943e7828905d604e441a40e79d0a039c28288b91baa0be448b8863109e14d46f483f9065e025427b846501be125c222899d0e8e1352073ceb314c210f44788e631ca6039a07ac4f7012a0fdc4788765133a0b94282805d1172218c16b84d50e16029c40640e79c2610f44048de9113d03660c58a6081170f74531837f0c82297c53187cb051229841f982fd0c76023c04584f511e226742a9810f01b203d2045ca6314be02d43e58a6105fa0ba428a851d004600fc07384cb096a138c04586d3012a0b6417b81f504520a643d880810a060ca2073c28914c618a452f87cb016a298417e82e90a3a039c08782fd012a13dc01f8a5f0de6020438a83290ac60d7c02d40e785fa02d417485150a3a008c01f87cb05122984320863b0af21b4c27b806105b20bdc39280e7002a01141af806913b60cac2e384968317062c1d7410b8276112207ac85b00b61a8c16d83591179036644184cb0f36119c47587030e620d02045c7d30f8e190431d8883021e13343cd846711c6154438184370432274415289a513bd00ce0198c6f0f9e297a03ec3ef04d5019603c84ae806700cc3e58a5e8067022c03e8a6306fe022c1c8812b17fe09641538beb00fa298c0f78515006602d4039807901ea0cf2019c309006618cc18a80d9190232240e38c93032606646498c9503da1d9c0958bff054e2fac05a862905120f74530810b00f6019422185708613022c17e8391054e2fac32086290c7a022c03e8a6314be18ec3e387d303de14743798309041e11541e1849b0996298412684670d721c0c36883a289370e441538beb011601f45318641051218a452f81ef0a3a1bcc31d87c70fa60c2401f83c30a16145436a865f065211fc1d1410b8402042c078433d87ba12b2184ca6303ee14741c8812b17fe0f0c39f8a61099a0e441538beb0886220c3d386d113821c0c1844311821200e407841ef81160e440958bff054e2fac05a82fd07ba0ba2066ca61019a282c0f7418b8e06119a0c4c8510a5101f60458391054e2fac320863b02562ffc2738549084e15ac28f818b00fa0c4452f885103120e242ee85b5012e1ad43d9431189360aa203ec391054e2fac31d86410116139c0958bff0a92109c2b5851f0316297c12c807d10a206241c48317041a1c842da81f70ba204e435a89f509fe0374449407d816a0aa40f083dd0e060bdc03e8a0b14c10bde14484ad095e0bda0c5c2a717d60004425818b03c20f740c0845d062201e419e8202862311dc1538beb02562ffc18882ac8a3f109c52f86290c7a1524320863b0512)) (q (ReplayFast.packedGroup 6 0x10c64ed86f31375015e14e805683270fb4338400b8016064a1fdc3fb0d15032e06581fe847708ec16b43bf8de60efa212c507065110861fc83ef044106b64ed81ac870f0b6442443718fde16ba163ca21058d03866c78da101c10b8e3c983b505c508e6671823919c1007600e801b06e10ac60b8838681bf037c6ee406b80d60ac21f3c59907cd0ace6c682b2883b112c22342cb99820b2a159c2a105650cd61e383348837025427b86fe8803276444e40578fde015a1f9c13b0ff9073e666841f039d0f9e2b484e887a3107c23a43cd8aca37a46f843bf94be185c20d4229853a1fb411442959b1a0a5216ec59f05b90e961cf8acf07490ec60fc825f133508fe16b823f0f610eae6c7854a8753224444684d68747275c40c421f8d06087a1c8c17108ee1aba1c3c47701110dbe27986ba80fb0fbc248807d039a18721b6c22f0b1631ba160cc8105810ace27482b3101636821a0c61712350cf6430893c866b12c43ae423f811a13bc11f82288663298444a855c865f1fcc36d80e4865b0d6c1f58354865719e4388857a864729841268496845f08bc0e3853312ee225a190c3c709610c5650787df078d0c365ff86830a7d0c263a683c685ef0bf442642e9806e0694171c69f07560ec44b042dd80a21cba16dc4f305ca0cd2169c6f108650b4613b8780859f09342d142818a3a0882003c281000d0b2e66a85ee81ff03fc0e3853312ee155a160c18b191214cc2c58c6f0aad066613782770c961e040cc429f83160a7a159cdbd0a690ac66de8536854f36f429e42a59052196a150c8291b4d0a6e3ec865a852b1f646d3427b84f63312141c27b198d002e13d800a816f02dc6624277816e331a137c0b70015087e10f855e84d7087c661422f854e1502095c2a70c4d03fe095854081d303a407f80f713b608ba134c76b0ed20b0212ec7bb14bd096e30786ea848b03fc2c341438286297a089c3fb022502160bb8084843322145314207892a0912101c3dd107907d63e08a6283df03a42a7412d825a298a0efc5db0ed618aa0d9c51d03bd066e17e807c833302e412e41978de60a0a0c9cccd083e19320c5c12b0c4d00d667a82b70326002c0c5864b198a32e452f87ef0069064e52f80b704b231bc36d87f30bfa1f3c151418f999a107c433418b999a002c20f864c82eb1da43b5887082af1dcc137415191c226fa099c6ed0265050e376855882671fcc2ce41278e8217d208ec4eb031d045609e896282270ac4278851504b504164f282c081f7207453040f5911a0e1a073c703104a0aa2071c5950fe61c42070c197115601aa06fc06b06da202c2f640bd830e1c240ff409f8c22176c14a408f81f6038c07b8a5f0de6187c3dd408394be1b9c041408b94be1ed41344089860e1474237408588321e2a041ca5f0c1614e202fc285095d017652f86ef0ee61562014c4310209007e0458beb054e297c3e587cf199a00cc4fd8627016e331c3c082a10016192c15e8029013e375408683ed14c2366453184f7012a31bc57a8eb3051204546d2801f002a00744ce823300e233d414e832d1ca61bcc4ed87a1038a14d4093866b0112023a00fc09f1b32022c5f582a714be1f3c57a87cb199a00cc4fd8627016e331c3c082a1003e04546d2800b0c960af40148dd514c2298c14485691b76021404487f30de602f41fb84f70e320bfc04a85090a26117c4ed811d069e0b5c1ae835b0106017402f84bf040502f605e817702fe21ba042c10d07da3a1404280e114c603d47318e851bd23acc29a80df065a33d206fc0e701be37f46ff833f11f6044c2008e5305a504563ec865f1b0904366cc85690cc103d6478837f105e22e447e80f481c3298c27b8eb30086135c0868387117219743db88630ad20fb46dd80e1065e0cb467a40e18a6a37a41fb80df08ca036e3a3872309a902160708e851bd20fdc53184f7012a3acc25d84cf074223c405180611cc607f4042800307da33d419680db1052039c6ff84bd0a6e23ec2008e5305a5038667a832d1052196c1f68a6301c223c4172841508620dfc45c82eb10c61342070c32d01ce36644148da50f423a146f48eb301c21d1c06f40e19d0a3acc196882901ce12f429b846481b73a14196882901ce12f406f401f8266298452f8af50aca110c0458beb054e189c05b800b0066331c3258781199a297c3e589fb05420af404f8d990ad219846c287d91b4a36ec29e82890f9e022417e802914c6375429a86711ca6092c00f851519ea394c1968a6300463a141bf83f709ee02547598115024e036c07082dd133a0ea41da84d4826710f453041279d0a398c07383be822b394c6378eb3065e37746fb8a2f035e06cc3f986f3022a298c1fb84f7012a1c1c640853b08420d844ed87b1023a0d1208ace63077d039e2c1832e813f298452f87cf05121d442ea808994c6147400f404b87ee0254136841100960b8a014ca5f0f9e0a247098089003f298c1bf84dd09ca132c02180e7084613dc04a8a61003e27641f388810baa16ac2e0888f08ee11ac3ad830d0052134c11386ff02a100a64ec837f09ee00a4295813309561b141e6401f85fa13dc04a83f113b6050c1bf84f7012a0fc4530892708b6045400f8703013e102423385c50fea238410786c5083a0eb421280a3024d050e33681430c8608a4038824106dd054636583cc8287) (q (ReplayFast.packedGroup 6 0x297c07684f70a6e37542b48d851b3232e4666814f0e26107c5f580cf0d062ffc07e84b10eba054c09580b7031e17bc42984e900520bcc1c387df19ea073c0d785f308aa11142a1829b037637a42f8858f059a008c026825681db249c42c80ed0802093420740cf97d6033c15d414f97d608bc067c2e318dd01361f78029040e0bf41bf84f70846010c2488e630872053c00682e5082a033c02681b4818b1234221821b1ca60a9a014ca5f0cbe297c530802914c6282c3fa886110be223430940879b3237a46c2841f199a21940c68540809f05542238dfd1bfe1d1c6f888fb01ba0cd40a94029809e297c30587f50f4e055c0438a5f14c2013c2b28dd50f4e27143fa886110be128c37989db124e204c441860b0046241c28a83c905460e2c67a855106460ffc3628e5313be130429b8569083e2fac0958cb9016e063c66681d50e2617bc6c28a5f032e36644298445057a0a6c64084bb18de134429988650eba054c1b982b50de6276c283845917fe1a0c3f9821f01d206bc2cf85f300520d142d2824306b608ec1bd82c2810f297c02787f50f4e182c0ab8087009e297c53087f510c2217c251801e810f297c02787f5120e0e2c3d389c50c160eac3f98087093e031402784f514be1fd4483838b0f4e12ec530837f0dc6066a0abca6104ea249c44189db09da123c46388db0d8a146a07bc6b3018b29844ed880513be0c3c3628322809f37a429b8569083e2fac0958cb9016e063c66681d50e2617bc6c28a5f032e36644298445057a0a6c6ea8c81097631bc44b84d1018a298422c8e53009e361452f8cf504ae13046f48dd50a6e15a452f81971b32107c65c8ccd17d6075438988650eba054c6f88e53025602dc0c785ef10a6111415e829b190212ec637889709a2031453080e1056a1fd4485837f07de249c27b845917fe0774341853d0476398c162878306de093c06e404f9c26013c1258cf510ca03843ae874902a608ec6f88540809f1e9c4e28a61124e1bcc40987f510be21843058157111a282c46e8815143e289c02781d1064610244af80f684af134c3fa41dd9bd2169413e858e833729844418935120e1954493885f10b2213c431847f138a27044d3819b0e0621a447388cd0a15066e0ee83af05ee066c28c859f053a03a43448526824f36646c28de919022fac6378569083e333465c8bff0d06087c12b81af0ede1d9c09345419bd2235438e823984721a9a29fc3b308b90c961af803d064909be666841f04dd14de52f86f313b626cc430885f0ebe1f3211dc46508ae14da115ce630921051616b8145047608aa29dc6910e9214ea29ece5308b2119429dc2790a6f110c11e84cf8866086a171c9db05c50eae33d84ce81bf0eac06f42a788ae14da0ddc1bb0bc60a9a093c5f1024d09f63a3872304fa17c229cc8790b361f5a297c9450a5d076e0ed872e89b71a8c26d43398cfa0ce20a5c14b0e751246729845909211106241835d06a9091652f86e70489015e0a7829d00ae110432c404d8f62013229ace790a6912463488490849f093c5304537847a10ca255c12b0956075229ace7f0a9910d673e8434847b39f411e444b9cae17da150cd8f0541110e7428442818b031422542a7854e112a1f6c3ed089514ce062867083770a9c33841b7836e06ea1c6c7bd07190ec63da83b089bb137452f43098de6297a07ec30901f914ae3a88a5e8a53217c43087ed0c1622fa120c40d06d5001e120835b000e1ec2129c5750b1a094a247c85f14c20c8c24788c704e90c8e4308a61124e23842e28322899b1334530451f94c2286c445873c89831bcc26042a38de61f943e382a286f7324c64a836106f5013e37982ed009d08a611481c482a327044e98150871b1e142db4047808e0e32285c67f0ef1055e305877502ad071e0e381d4820b17fc2c2409f8fda027c0824011938e00420b4c14502d1140e5318a2b1416221c39444ff94c2282c2b644fb85ca009a135c26b19a905a609d816889e7278c2bf44f1884e31ba277c9430e1d13b646b88d3122d0bce009801b0d9a2aac17944eb8e8e1f7a003c961000d139e27d86cc803f007c26ec6f30691135e6ea82c489a7297c3f48876888b02dc22241a785121f3c0d344d18ad213a2267c5d9077509f63ef827c88eb2fac23a427d97d62ffc13e430d97d60c3218ac5250fe908e665c87470e4608e418a44cd8f1a07fa260c5fd0fe6007c15144bd849a02aa23acbff0d0603f2082c1330209038665c8155088e37f46ff87471be223ec06e8ddd039e038213ec68304f9087e20f8ccd19722fac10f8a0e86db396423a436593920d92171c9c90dbe26ea11fc45908c90756095836c83a70a0c3c041bb83aa074c0dd81b9047e21520ecc1d703a607640ea82e2892309e47428490897727243cf44b5873637a21d1c7ff12920e8a11ece850a8908ee11e823a895f39f42a6430387ba0c0c1eb42c385860afa255c74d10e5126e6f8856902a5071e3a681c68923110c73e828f0a8a10ca22bce5708ad0b161618e0905890afe70382be891b242434a4475921239b2232c8390d29115e41c8e6c88ab37dc706444b9bea1a12223cdf51c1909be137864c888b09bc32544439d66188221aceb30c4910ce7598622867b182419e424593ce297a07bc0f704890a7e1df8a5e83df21740f7426b845e09aa0e3c29f038d) (ReplayFast.packedGroup 6 0x13f417385e10a021a2c02c813709ca0ba4254404d94be00242be877f0dc901263da84bd03f1008e014845b08d2106420b817108ee15f43bf842307ca182c2e0892703de1ed402880410092008c089869d018e12a41ec8589041a258412a83b1019e02ca020c9d910b2182c2e08927142a010419982cf1272097c36388a4808321644a28220805f00bc3bf8a5e805f002402088590a5e0c244f286c90b8200a41f28a5f0c16143c3f6802f137e1b8439c87c710fa21e443681f1042a20ca020c57d14bd00360068009010500365308009001a027c031802901ba05c423b83910bfe276c0208a5f0de622c4259804d06fe224406d404d8ff61b24014845b08d210342ff804d09fa12dc3e48225035a0b9c4c984c501960fe41ab862f0b3e0b5c030832a8197132441586b2809b1bcc4ed87fb0d920e8c2ff8029025a132c02683f9127619b40fe821100b20b9c2f48833086e03b2026c9db0ff600a4264882b072a1acc17380cb07de016402640cb906e088415c89a90195018e1d18029081a17fc4a389d904e2018c5128a610b82297c42c89470bfe057c1b382b904be11cc4df81f9025227044e2867681bb29842be8a5e813f00341b5802880c703bc3f78a5e801b003453040218b82027a006c0090bfe297c006837f1122036a006ca5f0012018c00684f70dc6008206dc5250f5d036601486d708ee249c364856f13b61bcc06c87af0e6e1ce42e589a906f1008649387fb0d921bcc4ed88770e5626ac010879101f6222c0b6885681931bcc22d86470e5d031616b835700ad018e004857d14bd00260048a608087036c46a40098086002400f8a5e801313dc004404394c2109c4938beb0d062ffc0e3812b19ea066413b87810172107c6668a5f00860efc65c871310ca0a942ff84591ca637a40148c6f07221d3415d81cf0542018c6ea856906d609042748e6307da0324014817108ee008c06240c99c2614ac1258d990d220c2c0a98df108aa1d2413c8435051e10cc2578e790e8623540438dff072e0654454810480c713dc004404394be010c3e787e68087298420f8063008613dc0044043801a398c6f48beb0d062ffc0e3812b19ea066413b878101723334637826b10ca0a946ea8d9907ce0fb4640830d14be1164729829f0cbe087c0708d85035e0ad406f85f10d2237c42c78de9199a2fac5ff868318de09ac4328dd51902087c06f8df1197200a417f85691b32116472980c904f2384c21a83ef00860a3c22d84330cda12bc73c874309ae13ac15f400d80520bfc243831f081a00341c286aa8013297c44689270bfe21dc37980090b62134c02e84dd13ee1dd40a884df123a1f1c49d83cb05da207c3c388f9092e200c31b825a80c7297c3f985ff0b8204cc3e8806314be21dc379885902b611cc3168348819311647298beb02561a0c5ff81c704ee1e041378ccd19721c4c2f782bd08ea12c41528dd50ad23204186821f054213a41f6824b0d222984070830b0e92054c13c8df1086a0a3c21984af1cf21d0c46a871d1bfa37fc3a385f111f60374133404194c2032428f802908ee1b2429182510ff614c42fd80410252076c0d240d994c211bc1d480d881db19f42c8814b0bbd03562558282819f04f40d340c580520e441f7837f040e13dc0ec8403012615840d2407d8592091a02bc2111065014652f87e30f8e170a014c0290bfe0c5452f404d8cb221d434b40298052276c3ce40298052298c5308a1d14be1dcc3ba88e10fe900a6026802913e6106c27b8a6114be03b402888630fe9014601488c305561b7416b83f700a221540e589db090a12540de851706d20a1c192404d9baa298452f80ed0ad236146cc8537197233340a78713083e2fac067868317fe03f4258875d02a604ac05b818f0bde214c274804d087a37a46f88455088a150c14d81bb1c261d24166845919ea021c02b8a6114be013430584d31089015e729823a809b14dc01484f705e6298452f80ed070e1f7c1f782fd1baa15a46c28d99197233340a78713083e2fac067868317fe03f4258875d02a604ac05b818f0bde214c27484450a860a6c0dd860b124e33d40e781af0be6115402685650d4a1694430885f059a128c03e80571cc614f203eca6114be03b401484f7009a249c30586a505fa13bc03e849f01ed013602683c31baa298452f80ed0ad236146cc8537197233340a78713083e2fac067868317fe03f4258875d02a604ac05b818f0bde214c274802909ee0bcc1c387df19ea073c0d785f308aa008c1f7820705fa11142a1829b0376249c6f485f10b1e0b340a28dd514c2297c07685691b0a366429b8cb9199a053c389841f17d6033c3418bff01fa12c43ae8153025602dc0c785ef10a613a401484f705e60e1c3ef8cf5039e06bc2f98455088a150c14d81bb1bd217c42c782cd0046081c17e8459053a0a5c1228c6f018a095c52f40c5818a0afc26b814d01aa0d740a341458dba12640a28659007a276c1708e6306521c0c29e85eb0f56282c19888a6828f073442a404d9baa298452f80ed0ad236146cc8537197233340a78713083e2fac067868317fe03f4258875d02a604ac05b818f0bde214c274802909ee0bcc1c387df19ea073c0d785f308aa0fbc17e84450a860a6c0dd860b124e01342b289430d4a1694430885f059a128c29e8e630cb221040a3404d94c2)))) (q (q (ReplayFast.packedGroup 6 0x2812077c1fd0e62039c1dc871a81c3007c5318a0b14c1036e28e83810d25022627e8293015e12a200fc01f01f213dc530838106fe147418383dd0c0a02fc2be84a90525007e07c82850a3a0c1c27b838106fe007c53086e301ce197c0f0847707ba00fc14583290c0a060405f84a9023a1b9404489db0942134c1b282c701321ea203ac0f90a3a0c1c09f401f8a3a03e4183813f01f205dc0bf851d070212a42ad86d700021bd42f383890b2a1fcc3d186170c6a19e200cc0f90702006453180f90c66122c25482b08033007c07c80190276017c35e80f68033036c07c8a61111a01d426583c505e6039c077801901f20384530888d078a01d4265801703c21ddc1d9837481df07f4213869f050a05c407e407594c2223400c80fb01f20e0407080e7141601d409e813b027207dc07781e105aa1ddc1d98a0681df29845058965132611dc446801f050a016c001803901dd01d607c801f050a01d410040fd8d5a03f206dc0db14c103f6142817109660eda06dc88d01b503ee31980f881c303e431980f9050a05c4139813908ee109c01f81a080eb1af407b401980ea03e400f82850032122c07c8633003e0a1407080f9007e11dc07d842d03c103ee0b8869f084e0692070ca6305621eb4254812d00f202ec10b807280eb132c07c828502e201d40708a6103ae00e40738427034a06a423c811481c3132c07c8a6101ce038408780f681c304f409d896303fa271c0f040758996122c07c86330626007c14281710f4a04e403a8477003614743294075817601d418d850314c1006e0708a628033004c00c801b00b503e600680070a062982006c51d001903de01f81e1053e0a1423b817103561e9434f40db941628b406d40f38916104a062c9c9018903c627284e301bd03be079866e805700fc1b08c95192607b43b3837b107615c403d8235011a0ed401540ed9132298a070c8990431037e1f5882c81bb298c2d484fd145a0bca06dc76d140503662c0825a808f011c0fe40d589ea2672064c41f199a32e40c580b7031e0322067c7750cc9032e6c28569006a1982064c0ff0595031e09c870501e10316142847f007e1a82059c477007e067a030ca6d12c211ec0d2401f877e297a006c00d14be298400385930eea1dcc214400d805204d400f8a5f0de60034305825314c2001c1ed84a2803f00340038a2b100a0184059400d86fe297c305800d000e201452f86f314c20f6c0628253022e007a062ca61000e220c49380610166032418c406194c2001c44189270242048c266400d94be001c062880514c20c3c4ed85fd018e003403086b302f60c8a064c4fd0dc501f613c807c818f001c3f984ee818b001c2fe87f881671d64003407d886a1d0c03e409f886a01f629a807c809b394c22c804c81230abc25f408383260dcc12587490d2209e4221823d00fb10cc10d40559bd200ba029c3b9073e015402980f080c707ac0344061928617fc1d3405782821fc2028c88305f101363a184350a6a133a020ce130cc20f9c1f681550081012e709819306e6010201bc109006d0106125853a806f00ec1af8398805f3754159875d1baa126c223402b823202b2011c373079a1152006c5ff000e250c01489a9074d00266ea8d991b0a1d740a98df10b4a08e42c74007800e298c5308a0b111a297c3948a1f144e1ac43ba8773124e297c2ff86f309ba0544328893b05d9001e5308427001200a40038171001a147452f87ef005211dc30586c90de6276c06d84c711161ed42ca833d03b60692006c4270052001c56c8009029205c423b839109ee0bcc52f85a10a12144c006800900520e4427b8927000e297c305851d0efe1f5420183f91429003617f81b7034a00dc26e82eb0512069c25981f303fa01f437f400994c20f4c00380090052147400682ff0d92297c3f684770c1611b422f89db01b6131c29286f30e3e1cac39b888b0f6a0a0421088b10b3e2544177826d0189003652f85a313ca170444782690685002601482ff001215a4014800719ea2fac0ea812b0332320406a8781017204346cc85a11baa107c66684591ca631bc44b851d1c26297c6f4865f1b0a214c27483ed04960a7c65c8713009e021c3a48457091a10d410d8433095e39e43a1844b1cc6049c16d804a801300a40038a5f0a3a249c30589471429001e530800714be0024294864e800f0024014800d14be15f4305802307ee0bfc017879707be0b9c16c85250056108c0148391091611dc18487c9116214041fd84b309ca001c0fe402f801200340118041005d00f601e81eb03490106014848713b6297c3f686c90afa182c23b83f705fe0c2422d846311620b7439b8951008213f414983a906fe0e141c180d880831b2401482ff01f201fa017c02f0052003452f80090afa008c026840d00810136014847705fe11bc0bf817705d61b92024c0450c0d010601482ff07ee19b43f686c90c1611dc4ed830908d622c406482dd0e6e25441af834b03fa0b9c02b402f8012297c3f683090e55008e017802914be19240b880090afa1dfc21183e50c16216400689270e6627642e0804d082e1064234845b00460184020800900521dfc108864908ee0e44305800d04161bf425488b1012212cc0fe84f7014501063da804900a21bec4cd8041116204f4089869d07b2201a030c02902e211dc1f284071066) (ReplayFast.packedGroup 6 0x214447888b13b61802042c01b032901ee03d83591122220c27b84210cda0284228855480f7006c493891280e7276c37989b280cb218c17f86f313b626ca02ec8530cce13a412581550e9203f2018c03114c202d447680ad019a006c47087f4805b0bfc016403180ca02b406688e100ba00c4530405d81f2001a018c03100ba019406d87db01ba02b406688e11226186c03987f5007e0a140b882ff08ee1ba2032ca1d14c1017605a8a60806300c43798a61016a1f8447b885f01ea184a018c031016a2982018ca61053e00c4142805d00f608d410284cb0d62021405688e10f5d017602e80ed14c203d43b8405d80ba213c008405d80ba01cc530405d800e11dc01f80e1000e0a7c1428477007e0bfc09d823300ee02cc231806f03c6036402e82df00ca1b5a02ec6f3020e03bc2cf834b07f203ec02e85950f322442077c305053a08b2070c49301de0384430885f1206298407a8612820f041c5308859003602d43d74111850a04e441a40bb90ca0102028c92907ba0142044c4a90175011e17f8046810f0c3c229839e80130a7c0044053853e021a00bc29f00a5005608880170111004e00a8012822b217c3544113802e0ff2006c00d005101ce0398a6280fb005c03e4111945a298a041c0170105013600b804c813f005c04f410f802e08aa025c0170095010600b80408217005c26d4107824a298a082c017047503f600b853c81f7134c53140f98682298a02ec05d14c503de00b812c81eb282c53140ef8406298a073c88d14c5038e00b86e481c326dc53140db9306298a06cc29114c5033e00b86e4819b1dd453140bb802e156a05ac88d14c502b63b98a628033006452f405788fe14541ee803f06520d741ad84bf00ad02764ce809500261c5c220845d00e21c9c03d8111012102165318775112a15da03ac35f00e20abc14c87b0806700cc1a4407380e61dcc0674073802e07d2018c503000d005e43b803114be005c0be877511c21bcc3f0401794be00c400b88630fe9005e018801708fe10c452f401794c2282c0188029093a00fc00b83270e06258c52f888d0fea297c5308a0b0052218442f89a70712249c30584670c7616fa029c5691b32361420f88650eba054c65c81cf010e06bc2b28510802f00c4530888d00520f74494801709a6244a00bc60b14bd004e009801709a900c600d8a5f0de6297c305803100a6298202bc35f06b2015a029c92709a6244a018c9f90ab100b616b8854804b0e24531401f8be61d5a00dca5f00330064012802d0cbe03e41ee8181053e078400c80250b5a1174142803f08ee007c04b83070df2132c00d85a909fa0e043d982270dae0fcc029402d91da298200cc01f012e006443b815b005a083c04286cb00e600c425c89f7098610444ed82d3130207e417388310d1900c601684190a3a00c2039c02d083203e414f851d0fd6136412a8a61004a03e449380cc805b21dc07c8073017602fc382851d095201d4018802d003e056c00086d9069203e430b809709720e243d9863501c501d625484e080e703e428e801f012e0dfc1f780730605015e22e82850216016a018c37f0dc900b607c802d0366298a016c03114c2282c0164031836603e2012c02500622234530403180ea298a012c0250fe624342fc8143049a2982012c01f02ba03e40128a630a3a00c41078a6101ea105c1244031806203e400f815d004a298c282820b01b500c61268a60804b1fcc485890d120a22843b9838904b616543188672803f007c5318057013a1dcc012890506c60d1a012c0f9003e298c04e8763050a00943a58255027608cc22484cb10d6084c53080570fe6185c07380cd120223fc1b186810cea0e240bc819d0b9d009653080f9003e298c04e87750ee6006402b87f30c2e02d41f78025000a078416c8923087e282c07384a509fe14b41d98a050ae618e42d3825b0d6e25e419c832f01c21722012c01f14c602743b180f914c202d402b87f30c2e0c1c0298923004a29841428013042201ec11a89f5011a016c09e84cb01ce13fc1dc80ad023619e42c885d2804b07f4505801900ae1f441f780f90072000c00f8a63013a1dcc3ba843f14c2248c1c0828501ce14b423b80e1004a151c16f80d906ed00964ed802501b2205c1974025833e009401840e1827a1f12063c48709f5014e53187630702298414282a908ee0f7401f870303020ca4249805b13ea0234265813900a6082c0fb83c50f65014e531876313ea04e41c083ef050a0e2400085a90dae07dc38284fd0efa1c6c19b8052816b03e400f8a63013a1d8c14287750ee6015c3f986171286195c1b18675071211dc1ee803f0002124c03d89f50236031a04ec01f14c602744468a60813b007c34c8a6080af038400f8a61005b03e41c0802d050a02d4531888d0aee1db402b8a6307e203e41c0802d111a198c2bb809d0eea1dcc1428095016a10fc30180ef0fee16a4156854709fa04e41cf868f04120f044f483110a7d03be531888d0aee06241c4405787ba00fc083803f08ee16a427e82ad092608cc02b409d81ce03e2016c0f914c60c1c1be8a61111a15dc0168255013a039c07c409d88ce26bc04e8655078a1a3a016c00101f20a1405a87730eea1d2c1c4861f0db200b41ee8310805b223407c83f101de22341be80f903c20b54491843f08c213fc48c802d118e)) (q (ReplayFast.packedGroup 6 0x1c4c2f782bd01160a945308d9907ce16646c2875d0376054c01182b51c2600d43a48104806f204452f40359c2629841608ccd19721c4c6408557087a014a009c08114bd00464ed879d005200fc1af83290102297a006c051000a32040058025199a276c01480631b32297c379845900ca13dc04a8cf5056e0a7c65c841f04f6219c05c810d10a6019c2b487a7010200cc283803f002e1d74035800d006a394c021856900520fdc00980370092398c00881e503d203446ea83e3029a012a021c04300ca01440028c81001633d415b8063053e32e413d8ccd083e219c05c810d14c2366452f86f3004a00a40338033002e1d74429856900d606ec4ed87a70a0e003470980351ca6092c14283f709ee0f841f18dd502a6008c3a480fd1cc60b9404e84410cda034403083bc8087158c19486f900e20d6c1ae8090806b276c028802500c6297c14f80670f4e1bcc283800d1c2601940028c81001633d415b8cb904f6333420f8867017204345308d990066005c3ae88530ad201ac0dd84591baa054c0118749059a010c14f805100ce297c379802513b61e9c283800d0069010e6f48df107ee394c087810501aa010a006c09509ee00a402b813f0019019e52f86f313b60bea032ca5f0de6276c17d8d8480c7065c52f400594be276c379800510b226ca020c4f705e50016012805114c200a43fa843110c6031409e80410c2e00a427b82f3000a206c0e18618800b00140fe402594be1fd453080e711ee217c012869880bf1174116851700da01bc0cf405d8de61fb439b405194be05d4263404b82a6012a01cc0390212018a027c4fd10ad004602789db06be17ac37980110849013e022835f10c6213c42c834f065211fc22887a6806b10f4530401d8276173200bcccd07a10026018829f003a11747318a61009e1be426587f30cbe00fc4ed86f30036141c3d580511bd2361401a85691972320413d84591baa394c27284e31b32107c02e8009012a005c3c88876802f33340c7806500e208a4194829902060abc2c883dd07c233d4019885514da0e5c05c8713090202ea004c05d00121e443ca87bf0c6a0eea004c031053e32e4640827b17fe0b042b3801d08ba398c530804f0df2132c3f9865f007e276c379801b0a0e1eac0288de90ad236640658d8508b23754729841f199a1c4c2f7885309d20fb402f813d02760bc40fe874104c60844046815501ca08a415a8c6f0b221a442ab86b3078e288c258870319ea0c040048e13002d017e37989db00620a7c142801d08ba1eac283803f0df2132c0278a610f4a08240fe825500f2084c03981e31452277421585950d8a019c12681ff124e06c200bc01700f90176018829f003a1174530804f050a1be426587f3007e276c37985070f5601440c3805d020208440fe813b00be095403c8075012a0fdc03f893f05ce0e740438505071901fe3f884dd0d9601bc215870d033d01d60b081630b2a01d44ed85d704461ed40ba8001022a1b5c2e4407580ce01ca02ec05d00ea02543f882290d9616440c84075817a056443b4073833e06ac1b4817702fe11b4044406783c601bc21582270d8a025c12683bb02f20e32032c09500e90176364807e80a3197c4ed86f312860144193870300ba0eb446588e511d21b2c36487f101790176441871a809f13dc018404182760314290899502d1006e4088a6100361d4200eca61003a001442c89470032088200ec1970009003e379850c800b01ec039835900ca2984002803109ee0b64042805d0de6003c0188073109e00fc16c84f700f60d640328a6107f20fbc0518031053e32e40428c6f04b202dc1fb8bff01fe159c02e8c810aae0fd41f583ef00e6213c01f807b1b0a00d41ac885f10c2019453087231baa366400e841f009e08dc05080d70906030c060837b1cc639cc194841d1ca601442f788771bd21ed40208ccd0641013e018808518de0fdc5ff805d1902155c3798073109e01ec6cc80cb10be218453087231baa0074729806704ba0fdc5ff80ff07de384c27b8d851b320a7c20f8cb9199a0324389885309d2064c1258083199a0fbc7098d851b320a7c65c839b096a013c3a4810500a633d2041c22700c2029404140a384c213e4051847f0f4d028e1ac88010652186c028891711220e82007c35506a6276c2cf800f109e0d64054400f801e0b6427b80950fba029c1d2400f8fe6060c051809709f219e4097890311fa07fc007817902ce16e2051c3a50146029e28280a681531bcc01f805107d20ca2052c1530eba022e4328cf480c310ec731405d810a31bc16c803109ee01ec039884f06b236640658d8510be21840328a610e46375400e829f094e16ec1c38e5307d60fdc1fa8e1317fe01741fb803109ee167c27c806106e21bec0454061839a072202ec351080a276c2428e630142017401883f70f6a1fbc0b9806108fe0bd444785db03be02ac48b8681116a22cc48f406187ea0fac01f835910021554194821d01520f8c03080f10675017637f80c9096a0172050c03f046e08c44d1883b08fa0ca2042c07b13921b9c4ed89ba80f701cc427835910c201945308031135201ec448824d09ee03dc26584770aaa1c0c51a887680f701cc42789a906b201945308427003611dc4938555122e1c0c052845b08be118c2e4856f126501ce0328a61006201cc03d807314c2) (q (ReplayFast.packedGroup 5 0x1a2435f859f0e6e06040f580eb00d1002e4ed8019053e13dc00887f31bd2197c2b480051baa361400d8d990eba054c6f880cb05fe298420f8ccd1ca632e4709800b012a0fdc01287f1045211640198c810d96167c38981d30e6e09b42f781311cc60a541cb800900aa2354125874908ae1234026400b93b6006414f84f7002237a432f8569000a37546c2801b1b321d740a98df1000e032c17f8a61083e33347298cb91c262ffc146818b00460b4438985ef052a002402a824b0e92116423280130fe6001417f8dfd0e820e5c2c881c5012e024c1c9812f084e002a009c8d5002601f42fa8e630be20b9403d81af003e0014213804102e20074023401f8052320414f8cb90ece33d400f834880531fcc00381fd00b608443d284e7011a132c09e86cb04520bc439b85910d8206144d484208023276c119865f046a0b5c11882370036001417f8007051600442cf802d0902122441d80df1346072c1a6811f081611741c7803b0926113422780e2802308cc1188237046a006c32f8005000e00ac01d801109021224228883b0925004600c829f1972006c002865f000e00ac0798c8104f6063c01d8233046a0b5c11882371bd215a46ea8d851b321d740a98df101960bfc1458a61083e33347298e1300922ffc3f9802303061c4c19f85ef0cce2354017824b08b203a43a4846500fa398c0148011111e2382015c00500f61172014c2ff05ca121c063832d101a0fd44948470804f011401c40258e7e00140038171079e02c2011c4f101fd007e5ff81cf0aae1f3c637401980320012009c36d1ca6116411f844b013d0046172842106a900361fc82e5004d002e00e86dd02de06fc0e089fc801301ac0dd4005853e001443187f514bd001622c8e53000a01440068bff004a00a42b480090016204452f400b9baa00a401f856913b61e74009803507ba158c00882e313b61e740058029050a00fc012805109ee0fd406880d314be19b4040805f06be0ca2005c005190201440068bff0582074c005841f199a32e438985ef057a31bc2ab808b054a29840128dd51b320f9c2cc8d850eba06ec729856902a6008c15a8029050a00fc27b84590df2138c272801f0102297a00fc3290056017c3d8809b013233d426e819f039e07ec0d784ad003e0f540828e13085d00d60288025000a00345ff82c1199a32e43898e5308b232041718c6f13b61e74530841f0116074c2f78d9907ce36143ae81530046002c15e82a50b3206ec15a8e130e92041401a8cf4801312ec6ea8c6f006e297c32f87f50c2e33d4021837f07de0e041ee83d7017e241c008810b0011010e64082c103a6002c20f8ccd1972) (ReplayFast.packedGroup 4 0x52f860b0062298400c843d14be276c0038427050a000400280030d921fb417f8477007e1bcc30b8a6100121b04292842080131cbc0ed8171034500062138a61000a0bfc0038111007e11dc37989db050a000c36487ed001a003c395805d001202bc1fb8317055a12a417582df0592002c0008005000e0c5c1fb859f000611b4231808f002a05ac43f8538801701dc01e81fd0422013c02c4009800e0014088800908d605fc23682eb019d002600380050006197c3798617001600344ed827f049a0084279800f0b3e1b2402e87ed0e5600fc23b8285034601dc3aa874f03ce0044244845f0011004617f8019005a0844419885706ae289418e400d8032001417f8007007e11dc37989db050a000c36487ed091605c43e181a304ca06e40ed86170ea21644016821110661acc1ab88470a41002e3b481428007182c00186f3053e32e467a8033002d002617f828b0902116c08987b110760ca2001c6f31bd2197c2b48019000a0a7c6ea8d85003636643ae81531be2001c0658a6109ee107c6668e531972384c00887f313b6002c0798c8104f6063c001835f004e28fc3f8400397fe008c38985ef052a002402a824b0e92000c1af87f3000a0bfc1728487001a098427c81c480070d7c01d80031ca600647098e6308b21a4403e88d502ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a40800000000008000a0000000000000100090a00004a4200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a40800000000008000a0000000000000100090a00004a4200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a40800000000008000a0000000000000100090a00004a4200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 55, 58, 77, 79, 84, 87, 100, 157, 159, 175, 219, 226, 229, 231, 235, 250] 0x40008a40800000000008000a0000000000000100090a00004a4200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j15.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j18.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
