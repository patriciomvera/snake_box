import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xe21b42682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e891) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63ac5d8ab)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2b45288d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c72869)) (.fork (leaf 0x13a26c4a81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc8589310)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023f460881)) (.fork (leaf 0x1d22a453889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb8569236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1962ac45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c457891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x124898)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d6394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc738e3)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1be35c698c7)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x101147) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x122894)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10613f) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45582b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c638a7)) (.fork (leaf 0x13e2744d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc157b2f4)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10e615266))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4e891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xdd5b3364)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846f8a1)) (.fork (leaf 0x16625449883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da3ac668cb)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x105145) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17a2744a88d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x121812)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc2a835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4e01c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbd5732e4)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xf61cc35863)) (.fork (leaf 0x1822c456891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdb5af24a)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc31853) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc568a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x123896)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea35469895)) (.fork (leaf 0x10c177) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xc4d82302)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746a89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xe05b924c)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da344668cb)) (.fork (leaf 0x10616d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c629451883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a22c448889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ba354668c5)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xca58d240)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xf21d439855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x5)) (.fork (leaf 0x1722c454889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba56d236)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c457831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xd95ab248)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb255d2b8)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x131832))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63bc758cb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd1d9c336)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc5588b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ce31c53867)) (.fork (leaf 0x13e2744d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc357f23c)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xdf5b724c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3785f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239454869)) (.fork (leaf 0x17a2744681d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xce595242)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc39867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x5d03a)) (.fork (leaf 0x1762b4558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de39c718c7)) (.fork (leaf 0x1722844c889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbf57723a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c456831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de3ac738af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b1360)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb6565234)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623445883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20230440841)) (.fork (leaf 0x1622bc56831) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2844f88f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd5da4246)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43a869) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x15222414809)) (.fork (leaf 0x1622b45282d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc6d8623e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x14224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1de39c578a7)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844e899) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12781e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a2334658c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x17e2ec5b8b3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2f45688d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744a88d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x120890)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e234466851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023c460881)) (.fork (leaf 0x1722a452889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb956b236)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646b859)) (.fork (leaf 0x13a2444688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c457891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd85a9248)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c437851) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb155b2b4)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c69897)) (.fork (leaf 0x14624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10c147) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd159b244)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11e88c)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f636c6585b)) (.fork (leaf 0x10f18d) (leaf 0x134838))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12689c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16625c49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc5388f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23a472869)) (.fork (leaf 0x13a2544681d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5702e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c63867)) (.fork (leaf 0x1722644a889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11d80a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c456891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xdbdb035e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e2644b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb5563234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc56891) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd4da2246)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e43b859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11f88e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11018f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da394568a5)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f821) (leaf 0x145683286))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe0dba24c)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12e25449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3544a855)) (.fork (leaf 0x1f61ec3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x102145) (leaf 0x13a2540e815)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7)) (.fork (leaf 0x1d22e454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbc5712e0)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x20238440861)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12581a)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1d439853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x14227c4d897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd2d9e33a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1aa34c62895)) (.fork (leaf 0x105177) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc5582b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc3d802fe)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4c821) (leaf 0x143856))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xdfdb824c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac728e3)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1be3646b8c7)) (.fork (leaf 0x20220430841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x15e29c4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xcf597242)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6a054)) (.fork (leaf 0x1762b45588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc05792f0)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1171b1) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdcdb2362)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(bitC h 23 1 5 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622a453889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11b806)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x15623c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4578a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd65a5348)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235462855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2c45682d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc758730c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224447889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622bc568ab)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x146685286))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe2dbe24e)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10f1cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a224446889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722dc5a8b3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xda1341680d)) (.fork (leaf 0x17a2b45282d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a26c4681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x120810)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e234466891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e460881)) (.fork (leaf 0x1622a452889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb8d6a236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c457831) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd7da8248)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3346288d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x129822))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ca2b452825) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb0d5a2b2)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x104147) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd0d9a244)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b45588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de39c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11e80c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f636c6985b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f89d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12681c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x202384688a1)) (.fork (leaf 0x1a625449883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63ac6d8cb)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x130830))) (.fork (.fork (leaf 0x10c145) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121892)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5602c)) (.fork (leaf 0x1762bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422644a889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbdd742e6)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1c23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c440871)) (.fork (leaf 0x1822c456831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xdbdb024a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1d2394628a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd45a1246)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea35469855)) (.fork (leaf 0x1021e43b875) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d81b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11f80e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23746689d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc59833) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe05b9370)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16629c51883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1da394668c5)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1aa3144a855)) (.fork (leaf 0x1f61ec3985b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422744681d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcad8e240)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1181d1)) (.fork (leaf 0xf21d439835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x85)) (.fork (leaf 0x1d22c454889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbbd702de)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822c4568a9) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e27c4781f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd9dac248)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1d439863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd259d338)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba35469855)) (.fork (leaf 0x104177) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec578ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc357f2fc)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459833) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f899) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xdf5b736c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1d239c728e3)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2744681d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xced96242)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x6604c)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x13b846))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1de3ac7386f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdcdb224a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x15229c52889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb6d66234)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba15426845)) (.fork (leaf 0x1822c4578a9) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4781f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd5da4346)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235462895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x19222424809)) (.fork (leaf 0x17a2c45688d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc758723e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c5b8a7)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xe25bd24e)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba344668cb)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16629451883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1a228448889) (leaf 0x114621440))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f63cc5d8b3)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3746a895)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc9d8c240)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233448851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20238460881)) (.fork (leaf 0x1d22a452889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb9d6c236)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2444688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xba16c2a853)) (.fork (leaf 0x1622bc48831) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd8daa248)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c436851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa25449815) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb1d5c2b6)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae34c63897)) (.fork (leaf 0x18624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x620bc1682b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c244)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc2d7e23c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d459893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227c4e821) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xdedb624c)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a62cc49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239464869)) (.fork (leaf 0x17a2744a81d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11d88a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe618c29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e2644b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0x107607262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d632c5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd55a3246)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e43b839) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1622b45288d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc658523e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3945a8a5)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f821) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe0dba372)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023846f8d1)) (.fork (leaf 0x13625449883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x102a03) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x103145) (leaf 0xea1541a815)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2844e81d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439835) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x87)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644b889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xbcd722e2)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13a2344580d) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee1cc33863)) (.fork (leaf 0x1622b454831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12589a)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1cc31853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14227c4d88f) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x123816)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa34c62855)) (.fork (leaf 0x106a0b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d88b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc4581300)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13e23c4580f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f891) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xdfdb836e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3446684d)) (.fork (leaf 0xde19c2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac738e3)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b235c63897)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x122814)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x79072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e899) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xdd5b324a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1c234466891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023fc60881)) (.fork (leaf 0x1722a453889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb7d68236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x19623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc54831) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x124818)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744d895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x14224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x17a2ec568ab)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e891) (leaf 0x146685508))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xe2dbe37a)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ae45c842a886b0e641bf8433868a0d1c14043f587ea2254215c8bd0529109e2d48a50884b2674353442381360822202c6ad15f21a9a200c84f10a60a0a1ffc39914a10fd652e8891044622521f7c31b06420a121f6cee31de50d3e1a78d4887c70d3c6a343dd869e35121ecc34f1a850eee1a78d4085f30be462d43af85f231621d4c2f918ad0e9e17c8c54874b0be46294307860e31321d1c30718950e861838c48872b0c1c6234393860e311219cc339185d0e4619c8c2c87170ce46154373867230a21b7c339184d0db60058c1e86d70cf45e44369867a2f1a1b3c33d17890d9619e8bc286c70bfc5d34335866a2e5a1b0c33517290cde19b8b88867f0cdc5c342f796f20cfc17b8b6a86bf0cfc5b3429f949a0a7a145ca49051504c65248130813f293404f435d88320d6e31586aa86b31ac430d868e86af17bc2f88a6a86ab1f244be893c86a71f244be87ee86a3356c3ec8d5c869f34f40008d3e869b294c3478adb0d190d2e5cf8ba1068714c452e433998460aac61243079882310c31b430198622a8c61942f9989e0abc62842f58ae62962179cc0f181a2f8c54e8be485df03e45fc400b801630245fc82f100160cec19e8c0905de2ee45e48bdb00160cf417f8c0905de302c5f88bf317c62f945eb8bc706862eda178cbcd15362f3a177cbf9175e2a4c5d8400b86960bcc19e8bcb06762ef419c8bad066a2e7418382f105ea0be418082ef00163bc47778b2c8017002c59d42ef85de2d22180c30116a50be617c8b6085eb0bd45b842f185e22e02183c307171d0bce19e833b05fe0cd419b8bdf17c22f3c5e48bb917762ec45d48b9717120d3417b82f316d22dac5b28b59019e2d5a1a6cb790b822dd21a5c33d06760bfc5fa8bf717c62f941a08bdb17922eec1a1cba7173e2a345d0434197ca2f8c5e68a97179d0cfe19f8b55054e2d5a19fc2f316b10cf65df82ad17810cee17f833917550bfe19d833d05fe0bdc1798b7b16fa2dd45b48b6b16ca2d640668b56867b0cdc5c5433b866a2e6219cc339066e0c1c5c64339866a2e6a19bcb8300062e1219acb9105522e4a183c2f105fe2dfa178c2f505e22dba17ac2f905ea2d7a17cc30105f22d42180c301060e3bbc7768b2a860f002c59c430185de2d1a17fc2f105ee2db2178c2f505e22d7217ac2f905ea2d3a17cc2f905fe3bb47758b2885ff002c59b42f985de2d1217bc2f105e62d6a178c2f505e22d3217ac2f505ee3bac7748b2685ef002c59a42f585de2d0a179c2f116960bcc17a8ee71dca2c8a17ac00b16610bce1778b3e85e30bc41798ee91dce2c92179c00b16650bc65a082ef949a2cf2005ca49165d00260048ad900150b8e0048ad700150b660048ad500150b460048ad300150afe0048acd0015001e0048ab9001500160028a7b000d0abe0028a79000d0ab60028a77000d000e0028a75000d00060008a7300050aae0008a7100050aa60008a6f00050a9e0008a6d00050a565278a4b14cd0a165268a4914c90a0e5258a4f14c50a065248a4d14c109fe0058a47001109e60058a45001109de0058a43001109d60058a41001109ce0058a3f001109c651e800a84df28e4005426d946e002a134ca350015099e519800a84cb28c400542619436002a12fca190015096650b800a84a72794005424d93c6002a125c9e1001508fe4ef800a8477244c0054235921e002a118c7ed000d08a63f58006844f1fa400342258fce001a111c7e5000d08863f18006842b1f8400342078fbe001a0f8c7dd000d07be3ed800683bf1ed400141dd8f66000a0edc7af000507663d6800283af1ea400141d58f4a002a0dbc7a3001506d63d0800a83671e7c00541b18c9a001a0d0c64b000d067e3248006833b191c003419b8c8a001a0ccc643000d065e3208006832b18fc00341938c7a001a0c8c63b000d05d6306800282e7182c00141718c12000a0b7c607000505b6302800282d7157400341678ab6001a0aac559000d054e2ab800682a31554003414f8aa6001a0a6c54f000d052e2a680068293152c00341398a2e000a09bc5150005049e28980028247144400141218a1e000a08fc509000d047628380068237141400341198a06001a084c501000d041e27f800681ef13f400340f389f6001a078c4f9000d03ae27b800681bf12fc00140d7897a000a069c4bb0005033e25c8002819b12dc00140cb800e12d400240b3800e12cc00240b1800e12c400240af800e12bc00240ad800e12b400240ab800e12ac00240a9800612a400040a78006129c00040a58006129400040a38006128c000409d8006128400040938006127c000409189320022046c4950011022e213800881130aac002408585520012041c2a7000901e613c800080ef09cc000407584e20002039c26d000101c60a9800480df0544002406d829e0012035c14d000901a60a5800480cf046c000406581660012029c0b1000901460578004809702ac0024049814e001201ac0a3000900ce03c8000806301b4002402f80d60012016c02f000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2fac5e883650bba0d2c1b0833f0c0a0d7c5b18a8116c919861b38bf90c9229445f28be9017a0cda178cbe317d20bc419b40bd979a02f45e7403b9c0200ec701417b82f6294a161c2c305960a0232dc0c7018a0a0232ac39f11d20e0225bca5109b212da328cc930d7232521adc6b106b51936202858d0d6a0a52302c60516ed0d9e1b38c008beb17d475d464b8bea3ae2324c36718050d2e1a58ba28bbb17745d9464794ba1f3447c88908c8b106c2068a688c8729741cf87cd1131190674b89db1d3118fe6d783231b6118f6672874119cd18ee70088bf1c0518e6672874719cd185627586ac8c231b1c0de8295000a0a12306ccf319ea33946738cd9156e3342305c72b14ad18261be8a95070d181e1c18ac106f9016615983b300b116b645d88b714d515fe42888550893112452f44c3882e05741f944b98ff2134441643b58cb6198c141436d87660ed41b4c5470ba10d8e25c8a5e868318d4351433d93b2118a19dc12f024d0ce6529812f048205ea183c4f106250c06338867305050bfe15384c285f319bc3338282825f04bc3118a5285df36bc1998db080170c0430382f9060e0cd461f833906d20d8c00582ff06760cf460f8c0d18422f341a082ef179e2f346078c0d173e2e84064857f14a10bbe5d38bbb05de2f3c60785ad17610bbe5e48bb7178e2f745f882ef18090d8e1b18bd706da0bcc5f6436986da0bcc1b48bf1180e002c61046078bde31a2180cc7d18f6181c635830118d9181e19a8c3b07460ebc1c8c5ef18cd0cd61c8860706ce301c19a836917e5181e60e836718022fe460d8c0f153e30321b3c33517de2fb41a0833785ee2f4a19ac2f706c62f6217bc3670c0e182419a83370c0a0bda304c34b1749181e2ee8bb48c0b2dd42788b728c0734bc0038d308c0335a40028d6a8bff35dc1648d788bfb38c44868e328bf33a3c4e78e8c8beb3adc2298eb48be33b4c1718ed486d73b6c0048edc86d30d8c5ee836b0bba0cec5dc436386d217c41a583628be317745db434b973e0d2c528808f174117be62e8a590cea317a104c20914ad08e6672823919cd17765d78549176117666068c0f0c0617f414a45cf899616822e5c2ad0509171e3e588988b7b134c34845b78c561aa22dac8f511de29aa28bca510736145c22845b1938626e22d4c5630996130a2d3c9c11371169623182828b3f1a9c2c6811f0529166e49e8b0d127d16564478a5c837f06fc534458d8d46064c353458b8c5e1a8a109c21314ad11062208a5e80b30fbc142805908e9161e48f8921050516163458a528b07017c186445393f2114c52f45778baa052c2b9c5e1052915b60e081c30501159e5348251042e083a2b0c399073615762d38a508ab7294c0ae8a53025a06940c04559843204b40f54557828a08222aac3c7078a0a022a9c3f707f629a22a8c90d062d153e41e88470529153652e8895161a225a0a5c5d5029617422a5c89114b914e610c821080db0824107806d0a67086c14245318bfe1804535452992fe25ec4bc897d052a17e42fd8a6a8a4339cc4c08e748a3b235c46d829489fb0fbc18a44ad94ba0a5428f847b8856225a0b8c6c114d5049e0f28a8903d100fe29185a0804b00945168a58807b1d243a18a6a8077233c4648294807318744a140318e8a1d34535402b9306261453540258076294c01e803914a200c401f80030056009401382a7024e271427e847502e212d43298a5882e3294423d8a5309fa12b428e89c508f20a540b8852108f61eec3f9882c8a430a0c2918a5c8a3b29442958a5c8a3724ac49482828a2f14ac52e4515993232ba289cce5043e339a288c65108c5143e50488610a1b1f5c260c8b315d222b2093c03b14a600f401c8a51007e000c15389c509fa049c32b84b483b32964329876c824f243452989c514a211dc256822309fa11e40ec86170506150c09384c11161076611181d90fe620b43dd81d7052a05244584509913229720b8c63102e2276425f4507824605bc14141d983b2077c41645058c2e183a281c63112d50d7620b835c8a0305240a785d689ff3a841688ea289fb1dec52c44fb852a1f1c44c44f99212115227bcb0713e513d66e98de889e738f415f8e3e897b3b0425e44e594560df2271c73514ad138620b8310899f2174432837c898307bc28d8294897f07bc1128970894b129476544bd894a3b2225dc97b12f229aa25cc445156210ea112c225045220aa25bca510ef615942d141ef83de07c441544b594a61a2c0cc86888447054c1118294895b12b452844b38ac21462258c61d052912be20b8312895b11dc24c8a588447088c113882a89571b9430744a1941e1282111c153044512a632986b30d55129e35986b714d5129676282d91d8d128e5658384894318d4395449f960e1db224ec16b052912062408a50893329443bd85650b41125e3178282892b05540cd8294891b1a8c57e86a489031684576859e853f1f6414f447b920223b41c0416782ce0a5223cca530d122bf4343447791ee2972111c22305290fd61fa8a5c88eb0c5455e831088e70b6423d42b794a61dec32f82b688e310fc52f42b794a613644e2868885630adc158828088db22a410388ae88cb18cc14144638c621a8a22bc7d7115111564588b0f115d11462d28a50889b0ef4224c4610875111e481890714d510e62318a1514ad) (ReplayFast.packedGroup 6 0x196632e865905051da629d87450d3d1d9e26882fe8ebf15242e8475d82561d6e0a1867e8eb304ac3abc1590cfd1d560a681550bad1d4632c85048e8f294429585df08a11d0e2bd8a5111d614ac2ef877b08a11d064a0893f0f92187c14a473f9236247414147398a761cf439ac4e315f61aa22b6c2810ada0492399c97d12fe0a5229ac5350a310d0e1a18a508e570aec060872a84af093c12b8a688e630104060815b0ce907460e881cf05010f061e183c105011cbe0d281a905091cb65298241025605ea395c04302ca19d236dc57507151b6647c8a5c859b0b3416782808dab248c49282828397072c09581e28da7395c73443d99c9a38a41ec46d19c0a385a347cddd1bed18466ee8df08c0b36d46e5435186a2367a301cd8b1b3d18066c58da48bff180c2ff45f999d634022facceb1a0d17c665f8cd48bdf32fc66d43a5874a32ba158c2b11915159e6388c8a87770ac4642439598e232121b0c3610db636da1b0c3510c0236821a8c35106c20e541dd8d5286a30d446c6436189560d8436c8d188957124436a8d028923123c3698cec891f123c3688cd6891f123c3478cc0891f0e943028cb088df2ac42278a570896159a1d2c36f0bde326a1b7c2b1074a321a158c39306de31ca01bc00f001a0a9c02f82b1006d11ae35f81b90c21098e332891d055618c430c84aa8267098c09940a184c60282148c46f05210e8e248846a85471244151428d891e0a3217bc2f707450d2e17b8bfd069617e460a439385ee0e4c2f88bfe89ff13fc2fa46dd8dba17d2394ce711cfd1c9e7378e7e8e4b39c473e47239cde39f2390ce531cc51c767298e608e3338841f147159bfe384a387cdfd1c251c366ff8e108e1337f470847079ba637aa382cdd51bd11c066d58dc08dff36b46e146fd8752365a1a7cd0d069d1bee687834e8df3338c67b46f799c233da37acce319f11bb665b8cca8dd732e4666400b8016329a1d7c00b19490e8e5fe839285ef0e8c17b8bd487472f445f5436b9d9a0daa1c8cecd1da102f605e8c8e86bf02f4646400b817a002c648433586be31d205ec6eb07220ebc1d180bd066a30f2375c35f18f11ba61af8c7686d73b3c1b544a59d8612922faceb10be9192e756864a89ff3a2c27f46dd9d1213fa2eece870bb917f674285dc87c738bc1f143dd9c5a0f72279ce2b09e617f471b44f389e6390a36dcd9d0c030d446c443a99ab20ea21d3cd57074d0e866aa83a08bff35441ca4351877617fc3008d4f06a2357a300c6011ad917fe2ff8d7a869f347c1a743739a3a0dca1b2cd1b06c9180e68b836087771b641dd86031a2a348c69246038c0634ca36cccff0dab33a4369ccd30da332f4347ccad0c0b325c2f7cc83074b0dbc637439398260d2a1b7c5f90bde0e941c98c3518220dba2f7c5ef18c117e65fd85f197a22f9a19fcb65067d0fb65b1833e86d70fb41b585f11db10dae1b58ee087db0fb42fc85f11dad17e61b58ede89ff13fc74f85f91d2913fe27f8ea88bbb177474e85f91d25177627f8ea687c70f8c2fe8e3a87c713cc72343dd87ba17f471c43dd89e639121ecc3d90bfa38d21ecc4f31c810ea61d483d906a2359a1ecc6011ae90ea62ff8d82874f0e9c1d483511ac90ea63008d72874f17fc6c043a187420e9c1a88d62874f18046b843a18bfe35fa1cac39507420d446b043a18c0235ba1cac5ff1af90d3e1a783951a4634b21cac6031a750dce1f183731a4634aa1b9c6031a710d961ee83651a4634a21b2c6031a6d0d861ec83611a46349a1b0c6031a690d7e1af83a9017a30e41d0435f8bde31921a5c34b074e0e541b98c36869717bc631433f86ca17741a58361067e0d7c30244db89b6013c5284171917622dc0b8842a8c471fd43fd83b306f901b60368a56824b0aac0b1814102491466154851f0a31149e15485270a3116de35885b680f70aa4040807a8b7b243446e8382816f294c35a85bc81370aa405b809b00f516a652989c30c461a3a29cc2a70b51141615585048a63295c09d85388a5325e44bd85310a51168e15f88d3122900fe528856b007d12ce15484b286b30d645294353800a0d4a226c44d14bd110e35f81b9181e30342f685e70c220444528417f94a2168c572842682fb294c0be8aa102fd10fe52f8443159610fa24fc49f14b102d615680b48d9b110c52f443b8876297a222c44514bd1ab63998a568d531cc452b469f8e5a295a34dc0070f4d1a463488a528d3300043dc42d185a227a216cc2d91439124e00287ee85c70b8c24945a18b42294234bc5a314a1157e156855e8d1b225c52e468b9126297204fc549013d09ee000827a8d13225452e450b8006142a343c2bf122919fe15581248c9f0abc3274677855201ea07ac0f514a103b60768a5081df03bc5284675854e00da0abc2af02ad10a616884288307060c529466782fa294a0bcc17914a5198e0bf8a5283030604529460f8556183a106c20d14ad083e1078a568417082c52b426b800e09aa108c21114ad19863468a528c931a1c52944df8d1e294a24dc68914a510f621e8a5e87170aa428c43678eda2962004c00909350cde4e684531271013e02784df14a502f61c580bd182e30646078c0d05e60cdc05e8c17181a179c607433794a2043c5fc8bfd17d20cdc178cbcd01862f3a05ec64906ce2fe4178836717f2198432480bd066e))) (q (q (ReplayFast.packedGroup 6 0x161c3e286988da303cc14a43d98da20f624cbc8171b0926565298183150606024c7ca57199e18f44c5ccd919dd043e5288be5021d1f7649187dc8a67086429949898c3a24e24c3c6b10c521aaa4c2ca5f08c2071421f496594ae22540ca81668943128452b485f90be15141c5460d99ea18346678cd890df21bc3a78294830b04ac0c2495f9246397247fca5302be23fa4aec0e901ca078a4adc52b05291d6e0b1875a9293018c270493592ea2be44b743438ef604ac529408f811e0d0a47fca5307fa23fa20cc311062a10643ec896a925f24ec57a894091ff01340bd48f38252086409348ed8fae1a62108ca5704222a44106488f825609040f145738492078a113c8350232089c14a41bd992632540dc81bd050904362ef857280e3078c03881e68217042c0868a68821f0bcc1c9810f17f1218e05d8a5105ea0d9a3dec8f311fe29aa38cca5d111e1a2a320c6411cda1ca447687bc8dd315941b346d98c821ef22ffc6d90e310f6643186d907b113ce36c84f287db0fb437444918fee17fa1d0c7f707410cfe1f6833f0922341a1d3c7f7074d1bf63fb86fc86bf0fb41af433587da0cd2158c33f07da0ac205ec3ed01790d4619f83ed0fee0d42247c3ed067e123a1b0c33f07da1fdc1b08dca87770cfc1f683ba89570fb419f84aa924f0cfc1f684911a010e961f6833f07490dbe1f6833f06dd0e4e1f6833f07250bce1f6833f05e51bb600586ec8dd7002c37546dd8c821b7227fc64109fd177632085dc8bfb19042fe472190c61c8238ec8630e390f7636c83dc87c71b6471183e2924b218c727492390c6394248ac56b0ade0a0a0a2c1450cfd00be0bd802f030119be0a382108ac7158c33787829227144c6794911937626fc5354907815e13ac2bb40b794a602dc26986b5120d1a263458b090d11243e5298691120f2bd42c2490394a20e6402180ec91fb339411b8ce685730ae415e82808bcf14fc4564569981e179c60642f1979a2f3c178856914a123ee097862103d523b62908e78918739cc4618e7491cb0cfc1f6836f0a2a1942471c31d063e29a246dc3ef05320c5a46cc08f0a95131e27384c705fd235e043821b03d523566cd8dbd1b7e234e31f8da31b0a363a468cdb91b7618fc6c286028b7b24342de8387017e0b3217bc6f105ed08fe11f825312e50b061c3838305821e32465c48b14be289c52c43af8fb21542005c3ed075e234463f88cf1196002a468c35f0015233e42c8c6a90c739244968e4a87db30c40978c32867f0cfc4318a5109ba0fb2466c90114a1232e19a80bc8f471e8c52e48c988220fca463c4ed0ecd23162a7847480af1944636402580ae009433a48c39332265c14a410f981e043c6064883910625ca460c05f117f010433a4899908e11d244bc0f30236174a067c0cf019a174244ac5d701e217423dac2150f69224e2f185e514d5224641d89bd10691e963d28a508a77177c29d85da911f2b94284488d8bbe14ec2eb4055804a015433a488b88260fca259c541096511e652989cd0c4211e2110c82f044220b2444c29b04f5221611381f11159220e10a896a910317ac2f48a6a8e771cec41a461b8a8e1cda1acc3290509025e52986b10c360d6456f869080fb025c03e487d829a05542e948758d620a52439ce671ced21be672874b19cd0d2e6f08df51c110bde2a0860a85e70bdc179834a90d70934535486387da013c19f48619b1e368a367cc930d9e325242ece73133239d242ccc93035a32520b8c1710d0e29aa425c42b098211543ea884a90af10ac260484b8a7a0a52424c62b12e606843554839917a14f445748279cb2399a411c39106d51fb61a086350fd9208664986c71929207e4828a6a903732ec661481994ae18a4355819f09c5204e52b86290d5a067c355474f99ca1d3c673451d9c02147470141958d520654305480f8a12054c2a548038f9a27043d74801858e0b0414047fb99261afc64a47f79a961f3c6a646d99c4a1b6471347ef8c6a27641a087ed81e61aaa39dcadf1065096630f897f126d044e52b873b04b104466078c0d0222044c14247eb8c1e0a0a3f4cdf91c1901f603e86768fcf383470e459f815e02ac07b859e8fcb0184398429d853a09ea083c10701d6174a3f1c42b115d1f8624d810909bd1f7e4ec83408fbb39743edce6b1cf11f461d986088f7b1b742fe84a50c960e4425e836a8f7703dc08e85d287070e0c562837e8f73330c66c47b7905e2c2441847b5846222c20b3c547115e11b40b385d68f6714b444d47b189a20a0a3d7c939033a25023d6c4c905fd1eae0d881970d591ea62ed8ae90ba91e9e4e087cd023320b408c883489f729741fa842b0a5a13ea3d2c4d50bc215723d1c42b052a1f1c34647a19382245c3a0479f8bbe14f42eb479d94ba1f34501854a8f3713644e6882c8f33150c1c5479788160fca3cac4eb0d4e046c2ea479394ae18d42a38a0f0c151d0639987408e731ce452b451794ba280c32343ff87fe0e642ef85168f231dd40ec478f903620644a0478d817e0304140420f841a2a94107478b817e03041e0478985061e0417f42598c5a1ab208bc25914d5045608b811514d11e1e4fa8a5f08a607142204783899a0bfa3c0c6690cca0a0a3bcc15f05011dbe52885290e66134c0bf476d94d612ec4e4893c8d0b052c2ea811d0e65197634286810b35) (ReplayFast.packedGroup 6 0x2ad2599c62b12fe2ad2598c0370865011650789f2806f01140638036965f011402e4b2d8cb60df21b0c913162e2b646cd83609657144c667417582de05d449c4b2995861e42593c4eb0d8e2a42592ccf1197617c2117c22f14d12c8e27387ac8beb17d41b24b21825e1d6a58ec4530f9a250258ccebd14223afa58bca5d1b8a21546e346eb922632d43754b1399be183256ec45115ba109a11bc23704660a12489cca9038e32aa379ca5719a2337448941c794b21bcc0e38a56961736bc41e8db096130e641c24b0592be39aa581c97d12811de60b08778826f1f5409b4afd8bf2124257dc17305052be64be892e83e307c4114893495eb287c5118a6a846332ec2898cc31315081e103823112692bce12088d695e31f5449a823109812bb61d980bb07010e161d980bb07092bae1a4837c95c7105c15a830c95c310a45344adf882e0b141864adb95b22fe42b4836e87272b641c9810e95b32f340618bce95af13cc6d34ad594ba23dc297859495a71f5449a80b3015e1cca09bc139026e22b2566c7f30ff20a0a564c08f03c52b1e4e0894095871b943738282845b0fbc11688e2872715a41c94ac1811e1a2a55dcb1313712ae64ec891713712ade338860e956b25c45878972955b13ac19e84050506150c44b4aa7825e24e2552c1510a99059626b866082c7058c0b2843295470eb41c78380953f05840af8432953b18742cd4a9b94be0ef44c24a2f86ca33bc68247f7825e05ea1b9c63512ed0d963fb8364869f1fdc37a8cdf069e33cc37e8d090e020dcc27a84f30e12369c2ff8dbd0e46374451786d889231fdc2484a978fee0dca37dc7f70df52a4e3fb834e86a31fdc1a843618fee0d82548c66b0d4d21ee0358069030121e673284671cd61ca436c85211cf10176063805d0ce91f7652c8a1f1125168652888f709b21682382cd8f1b52206c37f8dd10e0a37943848df90bfe38343918a0b0fba1b6240dcda911a918f6679860d0c7a206a0a9c15310f621e41134a8d89da1e0a545c62b0d761aaa40cca8d16362a2a409ca5710322bac4094a8f94ae2694141862f09c51b5e64986d71929266e72a8e5889bf1f844cd84de85c7113c1714a8d90fe21ec49b4a8b90fe21ec49c4a8992d62c6c4b64a85917a05244574a838c6a1cda540c5211ced29fe6d78db105de0d6253dc69114f32b7c26f4a77815e02cc3d14a758ee21df45354a6d94da2972539c005052929c621588b30a7e1152537c5430ba10fd652e83f50a5622ca536c95b07e9299e2768340924b297445c892494cb1ccc3ea897494c70fbc257421d843a085c5344a6190ee27f209fca57043204fc1084a5b862e2a141894a559cb221ca527cdaf0a9e36c2526c41f00c60c32525c6330c1d292652886f915b61d1a2fdc5fb0b451fde68982451a2102f63fb80bd148e322205ec0bd1941291e6498c95155a31fa522c2a70a351e0e2b78782948718843e68a41926e2c6c49c4a3f82360a522f6c5ed0be60a521dfc1c1077e051251eca2714b128ee529804f147309040c14a378a8e259251ac54711290a5e14b827a9467058405c48ab8aea15e414141ab80c60ecc18641a78356069c53440b58a460e2a025c8a9162a22aa01ac04b00a200d405a4a31993a19445144a2f9bca39e4516cdf91cd63834505895e945331b42b38a53193a327c42c8c7f072928961fb87968373294c09681b90301288617c86a2943b15942eb4a1b93b221d432b86ae942b294c358861d09bd27de484890d070127ce31a89d912d525362f185da924b1f2c38c48b388560a543ea88b289df13bc1864923898e1cca37cca510a56177c2ae46f58df21bd46728ce719ba334455b8cce84e31a5c0a785a0822f09c408b449f893e122c52f425f9272097c49e476988a627d44c242f197f20bc417947219b5e36c4422471d929a295c25d873312a61da21f1c3e30e410e861f1871c86cb0d941d0435f86be32823fbc0bd19451c86491872088cf248c72f43a988ce381470d43a7874e1fdc1d48d988f0b0e9c6ca44f3874e364a233c4f312490f7670f83dc849328542338a56848b091452982490f0a294220cc475083127764b9896f13ba1f64186493b815a24ea4f0c58713ed1f4e00a89f28d331f4c34c4999814e2662483c0a713c11ba652c86e8918302b448340b9817223023c8c79114b127b637385250db51d760ac875c8ac71fe42b1475b877e1d6a344c68914b90bde17b8a5690bf122c22989ed08810a2e3e7828a85131f3c5248288850f1f3c52482868acf0fb42b346e38dc6217a50cc7cd138220b250bca5f0aaa10f2505ce1d07b928064ec858c93fb214c2a1845493f3100c17149f785060be431786e113d127ce1e0888893d7214452f493b8e66187c49d49e98c32183a2b1c4ed0ac5279e276878293cb25f43ea896e93c7220c14a49e18146213c3eb899893bf1f543f7829493b7131417f485f8a4a217a4e8c3b307110bd626d849a8187030c17a8a5093931f343cd45ff8bfe1c721d2c36f074a145442c8c7e809318ec52e4035806a01240f349b19c12083e4928e1909e50196010801914ae14cc04c820e80a7083c52b405180a201940f3404b8096014c0f349a794a2114456d855c90eb1ad443a49a58de21bbc141499b83420a523f3c021003e04442b48a508f7f37e43f383dc8d331cfc3df86989333)) (q (ReplayFast.packedGroup 6 0xf9c1f2802713b2279c2958a2511ed2ace3e685948bcf22f42f344e58de213924f3ca530cae270c50a80b7122e0a543ea89e6944b294c32b89c3016e28924f3ca5f052a1ccc49289e712e9289648b854d0856064e529897f0c3a2ad40c9834c93cf10e44f2c4530d9921ae435841891a30a5439981990b35230663f88d08d8f13ac351402794b2289c013856514b1009e0138a5889cb151405a42dd85ba05f2013c6c714be23040e2866b004e1392460c3e907ca0f7c1f384c30cd6276452b8ab30c6a283c3f6860b0a7e1cca2b0c9170c622ad44988ab689cb27641f583e707ca0fa41ef88c9122e130c52f8b3306921b1c272845314062c3410988f713821584047852b03c604bc1aa82950b3e13544d9883689cb297c1a483eb07ce0f941f483df1192245c26189d911ee27043e689e50b3e13544d98836811b04ac0468b18842709141b3402787d60f9c1f283e907be232448b86c7004e27645998213109a0df448683b30f261114460879f08a60a544d18b06842727641f583e707ca0fa41ef88c9122e130c599866b0d8e297c1b184390426071452b863513e6182c29f89de84270f9c1f2843d08a6009c1f583e707ca0fa41ef88c9122e276410983b309c923461dd88d08d8f29643b586c6914b10ac295854c8fef12b414146c787d60f9c1f283e907be23243fb81c714be29645728a5f0fee10e44ec83eb07ce0f941f483df1192105c48b8b330692296433588a5161a23dc4e08561024614ac51289070d8e05bc4f34ae5887e114c4524ad3920223ac1c046c785061b1c266829503e220da512c1231382245c3fc87f3159a141c4f3c17308c60d5436886aa8ac3270447b854d0856167c2ae80f109aa20dc41585610fea1fe43f98aed169522964ec8349122e23dc3e689e50a96048c5a347f7804e22941f283e7038e10ec52f83df07d20fac4ec88c9122e1fda452c9d907d60f9c1f283e907be232448b81c7087a114c0138a5904260ecc515837c8fef213421c8b33109e0df456983b315f5084e5a78b5312020dfa102c52f167103fe26e80d991ee1f34416402781b2009a07dc637025e19fa06cca2714b102362298a030d9a07d40f44027811a297c1a480d901860f7c1f58a5901f219ac37489b3135e09143bd89e7120e0a0c15586310866009c30740f98a46150c36d4027804e1fda046ca59144e29641f383e506c6297c21c89d907ae245c20b8b330cd603641f483eb011a27cc14e89df0a7e12840e2820515ca2292046c3e507d60f9c1f48a2506c6297c21c8a57114a297c1f383e514ae1114227836308b6071420b866b07ae023448b80d907d20fac4ec80ff01f203ec37482450efe1dcc51189a316a212ec15f821d14d2084c13581bb1675234628a80570749229e6cd8d911b462342452ca5f07ce0f94222845306c610e41eb866b01b2030c5118a1f13461ba448b8b0713b22ccc3b988a712f225ec25d88f1120a22945a748a792821f32452c10d114a229c2eb48a5821a16b453584c1120a22943cf829496a723ac4268b4e96a3166c4b98975025e18dc3ec867f16a112ce29184b281b3036452c4b4b89d62d245564b078f962c0a4f2cb3313b7249453646c789d2276a35fc4eb0529036658380d8877f1afc3638294827304ac1df40d994b227641f583e50186071c52f83e70272114c366843d068a104448b8439082e2ccc1a480d90176196c155812b0cfe18dc4f2896b0fae2d2c091852b05060a542748acd13b52d2e33589d911ee15342ae842a81b327641f280c3038e297c1f3813908a61b3421e8411122e10e4599834915e2043406c852b16960a5206cc3eb07be071c09c845307ce0f9452f843d06921b3421c8411082e276448b8b3315e223dc2a688bd01b210aa572cb190cb504e652c81c707ca0f9c52f8ae506920fa40618411122e10ec09c89d9109a213c58a843916662b4c57d8a9912022d4c2958295168d2d4e2ca87cc95f704e408688a5052a14f43cf85db114213b457d896a914b230427588a50bb52d4613d865a962f339411b8ce695cb296420b8b170a56104448b8ae507be0fac4ec8925166603645364b4f924a2ccc5368b4d821a2d2e46084eb16932ba42ed4b4793821f340ba8acd120e276c274828281b319ac061810d164e13ac548864d021205f406c876102fd276e18089db05052c66095867e962f23dc3e6854a90d70ab41f7455d81e2157407581090d4d03c6078811b0d4d208e15682948c972c542ca423b847621aa25ec5dd09fe192c25284bd10452b662a38a0f00952a067328e671501266e32584bc92271f5c4f9410f95b2043a382cb1716321c1243ccb1910f1190658c8467133619021d2c91315b20e921a7cb1716320d3a5a2cb190c8123964898ad911c91b6658c86d88c0b2c5c302433f95b2244c19f4707962e1c1a27acb1709e90ac656c82b086a32b644898350891f2b64489848e87772b641dd44ab95b2244c255492795b2244c493436f95b20dba179cad905e5145648985148ddb244c376400b9226002c65b8ccc894b2c6425244bd963212f25a1cb171b9d2d064898cb4967f244c6594b3d962e374259dc6370d552ce647b879c936b26d41b34ab387ca0f7c1f483eb07ce27644648635122e2ad2222ca5f088a2acc21e4b378aca04342d54a2189da288254cc37f15320e1a59ac62b0362) (ReplayFast.packedGroup 6 0x79455081e68e9b1454662472d8a2a17c2394cdaf1b621c844208a6a8db312ac677851511fa06f233ecd911b45169617c85a48cf717c457e46799bea199e6dc8b431bc1187e6d783291b6118164538b428a231f34563450f8fda0eaa25ecc93192a06f415683be89573314667898f19b22c9220cce5907d337d44d842e39a0a0d9203fc07f0ced090e12182e287cf12ac24843ab9092278a1b0c72312be1f6c36c433d9ce6260473a402f8822105c01743398c6627a20e5c7cd1382187a0b2ca030f41054e29e84548087010c33a4117848e0eac171402f94b228ac2888117038a00ba05cc0bb076602e4219837c822f29643358a5712261f7a046c3991382280c28b86430a4a2b340a9402f811a009c528851107d200bc52c866b07ca0f7c1f583e713b21e5c20a8aa315da0ecc1ce837d02ca19ac4ec835b01a20d0454886a30d7218dc08b416594a602e42198165135e2d920b2ca5304820874095872d01c607aa08bc21d0422116c0858a6904a208f413540d189d617242e68ae4811b296433589d9011a15d42bc851b16662b0c0e5833c811b034452c89d907ce0fa40138a51005e144433583e507d6023451389b3135e2d5c5b1811708660a9c45f84f108c60afa08bcb57155a0df2046c1170a2227641f383e907ca009c5288a590cd600bc51384bd068a0d1c4e280d107d6090448b87cd02ca2c6404686370d5619e449c4165850222fc2788a9108c6059208bc0d107ce0fa4288802f13b20f7c0138a5114b219ac1f58241122e1f344e08b33144e045c15388bf008213c418583390cce118c32a8355164e12b4561411793821f3448b83e90cd60f941ef83eb07ce27641b084eb09da10ac08b824105562c64095808d158618dc46b81810d121aac28f846a822f10cc1bf811708790d863518637163210cc1be894f121a1d7c03d42bf850608862a189ec822f114c32140d18a2227640138a5114b219ac0878be514a60d6c08b82a7044219ac4ec8575148a0342110c221165226cc4d78b568443245c52c8a5313b20f9c0138a51005e289c7558cfb021e0fb405e8b4118fe32245188b3f199231ac1ca86510a2a33145898d09152e32ec2f7851319de34141b2878517ca144408b82a70dd61bd454983a70cd6375c70a82210cd60d6c328863b1bda33ec2758d9b1b4e1bfc46a84f5167a1c246f28df91c1a282c1f1836119a218d450781670a8e27cc5a986ab047e242c48287d7134a0d9c541874d14e90886548846302c903460e5846301a1072e27585c10b862b920b2c9d906b61ad421582a7138a29441f483e7158627f42a1816513fa048c48686550a99059648683670a6a149c32a89b3048a19ec32689030441045e529866b07ca0fa41f389d902ca15d42bc851b0a1e12f421982ab01a322ac5668b56805f29643358511004e29441f283e907d60f9c4ec80c3017603040178a27136626bc5ab8b65155a1822017c02714a2144452c8be5021e030c05d80c102ca00bc06080c30cd60f941f483e713b2289c25e843305561ca41f283df07d6276458c82410c6e1aac35c867d0cf206141b380d1039626bc302402f817e276448b87cd13822ccc513894f082a0f7c1f583e507ce0fa43cb89d9122e2ccc3e6824101822a54335843306ea2c64095808d0c6e21ec017818111ae1aac3518ab5050a06ec3648b270d8611ac2788b5f085614f440782bf064a115447a811708312ab621d890d087220e45788849052a13ac3d68aac96cb10cc5b1cb65055613ac2768b6296cb1a8c31b867f025e1f344e08a0312712d8e5998a0308561a242928ac3959a241c141494f84820f941ef83e907d60f9c4ec8609142e10ec486845308722a9c4258b27030118163e6833682cb0fb405e86eb168231fc6448a31167e332437a8cfb1526385433583e507d20fac1f389d914a631ac32883950a2a33145898d09152e0e9c5138eab097a10cc6eb82ab0e520aac3358a5306b61944635863b1bda32ec28981650bde13ac2768cef0856366c68283650f0a369c37f88d509ea2cf43848de51bf2383450583e306c2334450784c10fae277c4d2860482cb19ac529835b138a2a4435186b50c6e10ac33f812f122e05942cd853d12a6253c456416594a627342cd83550e6621d40b247298f221b9c56689af16ae231c56146058a6a0a0a25ec35b0c1210ec4868439109620e4057864c86c317c457e8bf90c7637b463f8e6509d610ac6cd88a7168637846fa8e09041e119c7358729097a0f643088351181e16cc2dc845486a30d441b0860516c318fc6c2491394ae283c31a879305ee13b4377891296bf0b8c5348b5d88b62d6e22586cc8c3f187c4a14b598c0618125abc7c111d92d5627887de96a7283c4ef89f296a3052c14a4b4f815610ac29e84f8968f22f43444a818f96250a288ca5f144e2962013c0270aca2962287c85114122bc43268839117a170c2878511050512f67328e5b1502399c25e4b3b89a617840bf4b398c5e183a57dca530cae270c50a4027804e289c52c49b5921a2424304464d86b60a54275864c804f009c52989b50ef6296225ece7b0979244e141851b12252b96215845493cf1f5426049b593ce071c4da4a25821a05fa4f3c3e707ca297c0138a5313b210444f38349109e214c21e83b508a6270c48b8b07032602dc14a88f70a562c5455949e78822)))) (q (q (ReplayFast.packedGroup 6 0x10e4425835706c915862898a53048231b419a80bd0dd626546c2834f1bad0d9627585d481f3276452c81910c8e28a459f8c6d066a02f43758b4119921bd465d8cc316261bec51588cb144e0b0467d8d09152e0e9c70a8eab0c761e5c3f987f9134a33441188d0506ca375c07c42c181a227043cb8b3305921fcc3fc8acd0b4a0aac2b084eb171a10ac29e84550c8624341608381018210ca323ca57141e27643cb87f30ff22b344d283038c66260a17ec2fd06061822184c0bf01822a543c68801086609ec18482c08137020404d45b38f2e280c566861916f114be52c8a2b1c2a289c75588cb18da0cd405e86eb16820344048810f14522cfc66486f50c7614bc37886e719f6295c66886f3152634241188a971a0a0e9c1b28dd701f114be52c80d10122043c5f281910a5e088452c452f9456232c4ec80d1144e3aac2d98dd718da0cd405e86eb168228a459f8cc91976330c70a8d9b1cca18ec7408e550f9a1e5c29082c91bda1e4c289852f07662c2432a8d8519f60d3c6d78db11616211c2568b328a5f03440e285131976294c1208a2b1c2a289c75588cb0c762fe43cc808f0ab233ec29745b394a6090465d8e1513b2034431d80bb19f62fe43cc808f0f26144c0e285591bae14be6368335017a1bac5a08a29167e332437a8cc316261bec6848a97074e294c07c83651a0a33bc2f783a5166611ee6078c0d155e044207ccded1b361e146d386ff11aa13d459e87091bca03e2178ca0f16e103e67408e550bfe03e41b0417385920e0207ccded0f7d036e0978b7881a3289c52f409193b229640c88a5301f2071c5138a2b143e2c0451188cb19f61d8404887970a462ccc23d409181a23aac4ec8a5903222e3c6368335017a2d043758a5301760bc45148b3f19921bd45498dd7012223dc297879c812332ec6618b131a122a5c1d3879701aa036c05d80c1152a38540e38e650c76276474082c916221fcc3fc8acd134a0aac0b9816f1bda33442198ab504621824682890d01220eb41b2879f0f0a39545bc8b8d0a4214a43828453169636140f3840f0ebd034640885b30f2e276458887f30ff22b3432382ab0a5603440568b8c90233aac5c78c6d066a02f45a086eb05e228a459f8cc90dea2a4c2d98cbb19862c4c6848a97074e1e5c6eb8e151b3618ec74087f30ff226946f68cd1046234141b287851b4e1bfc46a84f5167a1c246f28df91c1a282c1f183608b6723dc29786e5159a2dac3ed84cd0f0626f42d587dd0b6616e445d84548c8f09043ed82c915da039431381e3025e166c294897f1721189e229864681f3276452c80f91022189c5928a591446287c0c885970ee623dc4ec89c1170e20fc5c44811959a1e5a23dc8f714ee2cdc26a881108f52e4647b85ab0a9a135421540d18592188c05c843302b603442d24b8f94ae13945c786ef159a1e5a5c7ca57141e2e3c3198982971f295c2728acd0f2d064652c81910aca2942597c9d909e22a1c2d24191922e29644ec81910f2d260e52b85470c15064652c8a23143e276459787611622294447b8b8f0f9a2b34291803f15ba13544058529156a166c4a0819113f610ac4c14b2f93b229643fc87f31622288c50f8b2f05062e3c4ec8a590ff21fcc50f8a2316222cbc1418b8b170e25f45288773172220fc4ad4b9194a223dc3d28b88971f29445c38529057a13540bf46278c4e2ad40ce8ab68c37283c319861a970f2ad40b6859a907f23dc25d88b7120a20fc5c34b8d97160a54399835502da2ad25c5c97f0c4e2ad25c4c42b0a992e1e29486870975260e449810d0faa260c2494b2f81f2294215eca510a521ccc2958adc812b0af4597407f818a025403f48799d5621e2493c15b02b20a02248c92709212c26159839916122e165658aec965f056c5974b83940a0b62569ca510aed0b763bf877309750b6e16d82dc89470e6c2518ad2970333bc2fa48799bf6383450583e310f22dfe1078e0916fb37b46fa4a7d88561ccc53e82948b7716ec2d24b4d815e2d325bdc295000a14ca19fc33f06c92de64e087cd127120ce4198b1110552dde3198b6a96eb151c507888d0bae22543998ab512ea18b45b9c7d502192dc64248b5296df14f42af4b4992f212ec2d688f10a9915de0868b490aed0d867328e550a420d825b6c29d00952dae5668b5705052da645e868c96cf14542f74b4f81622d3a5b2c4ed0d451ff63fe890696c7283c3eb892913e529f63ea87cb092506060c08a7d0cc52d7e5148b3e968736ec5a142fb87320bea594c4eb0bb528c628a8a31192910666f0841916892c9e2a089ec964b2c041b340b5816a0a0a578c2af14fd2b964498adc9577270448b8aba946331b45188a528bf317e42484ac393822ae2557c0050bd92ab60c1812f12710d2e1a5820e9543119c73546e1892212f42fcc72d0bf10ce63708338895712ac2898cee948b231441542338466055a518c515074a110c64949f99c1a37845058df507c626c432049e99a122a5a23fce73130239d21cbc47f072e090a4f1c3c1130926e664e8b3e90df2084437414582560512235c46b1929263e6dc8b428a6f14dc28c494f86ae1cca489c3950a29240e0e481cd0501093e127826a91af13cc1b28704914f0ab453f487b9a0a0d946c744b38de212ca3edcb0113711e5e4e08917160226e2105caaf04151d7e4fc821c83cb) (q (ReplayFast.packedGroup 6 0x3a045158a23144e287c67d89ad148a04843fc87f3134a0d9c07a8547083218ec6f68dd718da0cd463f8c8917f20bcc1ca875f02162f945188a8d05c6366c05e8cbb198e330c66f860d13d21e146d388d50f7e37e4706800b0dea0e9c37f84f50e12385450583e31d561f340b4858f0f1602c440987690e662b1a2c7c63b091629645158a451bda02445138dd719f631b419a841f18fe32247408b01135a1fe43f989a513b2288c50f812106ce03d45fc82f3072a1d7c0858be514622a341718d9b017a32ec6638cc319be18344f487851b4e23543df8df91c1a002c37a83a70dfe13d43848e1514160f8c2a38eab0f9a294c0b4878b06120aac56685270a6e223c52784530a1220546c28d8f13f1160635d86bd14d510660788b2882d331b419a80bd1976331c63f8c8905e60e543af8cc319be18344f4878500161bd41d38da70dfe375c6f687cd02d220544038d851b62363c4fc416997ca375c52982410a121534229808f152e01c46c28d8f1caa368c4af88a70831042e2a387f90fe6269447b82390b2e163c566854d0b66176c3178ab7117a13ac309829481eb375c1648ded14a609046368335017a002c65d8cc70dea107c63f8c891b363aac70a89c113b20ecc5848aed017619546c284a501ea1fe43f989a50472165c0728acd0c4e1b440f140f597ca0e4c1ca875f1986337c30689e909e6369c37f8b3f15da0e7405d8241081a106c321854d08a6023c44781e3017205a407a810b07a22a52090cded18da0cd405e800b1976331c37a8c7f1912366c3fc87f3134a3aac70a863b14a6030c6eb858117ca0e4c1ca875f1986337c30689e9074e2abc0e28ccf1026336425582e30f0a369c37f85af0592375c6f68d9b1c2a0ecc58486551b0a21ec2a68121159a18bc2e286a28b5f2fe42a38a310aea22ac2c58a8f0c5e16bc3558983181e06dc503893b0e522d02557cc6d066a02f465d8cc718fe32243f987f9134a16045f28393072a1d7c6618cdf0c1a002c37a89e9074e375c6f68a530482366c7558e150f9a18ec5578cbb1986337c30686f513d20e9c16480c31bae37b46cd8eab1c2a1f344e083b3161219546c284f31b4e1bfc59f8b3c955f2fe451888ab151a18bc55b858b05c6184c27587850856369c59e86ff102a201c5574b419b2227e2557cd851b622aba59fc8b9117a21ec056862911a21aaa43dc8bd0c7610ac527882113f2145443d4b3d8ff21fcc4d285090a9a114c047812103c62b34368c12f0c5e2ada2c0c8f7122a1604317854d0b662adc35186ab117a184c3684a458122107c52c87f90fe626944d68b0113b2294447b8239159a18bc55b86a30d5604bc30980f3085615941098a45038a1e4a522cb3d13b50f5647b87cd076611d452282df167e0f52522c54d11ee14ac2c88a44967f031c1c04b3d9592153259dc2df10552b262298ac893c31fe43f989e0965f0f5c1e8843a959f2b3c21e4b1d8566274249dc5f115fa23f449d4b0b85e60e52573cda715bb36f43df43d5839a0f040e681c905720a0421983d490df3aac546879d19f637b456e46d988661122255c4ab0db233bc28a800510dd21ee546887a95bb0b8c2798aaf9b1e27e66d38dbd0e0e1c244fc4a97809a0e6407643d584f60f541b14a9588b22d6a312c9210dde184c3128ab693f3368c3df898f1bf227e2549cd8514411b864c78a211616187c37048a798fe263c4538c6d14a6263c5108b0b0c3e293c25e82af09221f9c53f4a8d9976330c2f784aa94ef37ec7064a29992606ec64a4a218c022d0c6cd8602892332ec2478afd165612424decae70d1922c645e88b09333037c4d2422d845a08ac471456b804201b604c806c89cb02c40558a6c847315ac272422f99ca339c11c822e932b0fbc23a493b98da294c57e84910e9e11ae2358c9291af324c1df8c9491970ecc444c4330c0d217e1a28888907f0a54215855e894723ac25146fb8146024c51046998146029c34c43a78df60e9a408ca93074d1bf637d86fc894b2a4c37e4391894a0e42383cb3d0e0d1f4e59e8de68f7f2cf46f2435f86be2d0205ec0bd16811e766858a968ebf327c59f475195ba2942382c8e9121a23e41628386828b07040a246eb96762942319cb5d14bd17ee4e78b1c8b67032c53b45618cd22a32201c0b112750e5e0518998869f00443e94339923a0ce2160c403072d08165928a588323081452e413191e217ea087c6ef123a18cc3a840d1825e04c2048c9d914b202443fc87968123158452c80911b36289c465876b19f6034452c89d9021e29642ba8090821f146c2d940d18aea146c32380a905562cbc6368335017a2d0465d8cc713b2296406885130322294c0488a2b0186375c7558e151cca18ec3758e810aca0b04087879714520b2459f8731086a37b466184331b0a0bf46d78e550a420d3a2b0ca590122295c2ba85610dde191e28d8b6a8ac3295c50785751306146c5bb4091922e0242297ca570de2151425040f99a12341454b88d6812329640c88a5313b20344048810f1456232c29780f90a5e29644ec85b281f3191c07c8a870f2e0b245888acd0e620aac2198609121a0ecc51588cb05fa36bc6368335017a2d045148b3f199232ec66189d901a233ec70a8a271d56288c50f8d9b1cca3a0472a8b870f9a14845c5897b12f237b40e2863b031e062c2b08aa710be) (ReplayFast.packedGroup 6 0x7140b68a27088a113c1628609075a0ecc486836308be10e431987cf082e24e457c892f1312185c116884f080222ac26882e9055a14f40a5804b157a175c06f85ed0f6e095c3ec831284af022419883330a6629a412b8285047a09aa174c0d30e6508b642580d3014e028c5b540d3915622542a1865905062b34263403994560b14395803900e7122403b83c7116500e624482c5082e00e40b183f305d100e620b8a2b058a12244e18b0907f2295c51381c50c661cac1cc81170f9e0d8c304838302da10e422f890d018602fc48b892f130200e449c8b15109e214c0978617050619642b6807304fa08b452b80df01a6052c2ea87330236000c2c28533048a23ec04788150b2908b62638733055a14f455e804b155e298c471822d0276272a01cc8390186295c3e780391272000c44a812f0c2e150c2b6800104fa0a0c32c8533098e034c27385d50236161412288fb11b220524e5c1af02ad1db63998a9d02cd06c63b689cb0eda27fc49c4197832e06c434f454b9272141c2a548cb9bf227a44654a31917227343e785fb127a0cec30e84ad0432086c001889514620a12573c77104be1db24a7c97912f6253a56ac0f511c9078e03880d103c52b06120817703c52af627880630ba12ade5018090955f1f641894a9794ae11840a38208952b187449b466f94ae11843374a8f810602242a8498b9986262c17143f987fa130a08bc3f9022d29b62b389b90ca1296e30b893884d706bc1354a45848a137a518c0830112296a3a1ca510ae21dec3a186eb0e65281e1d98b2c93f3153c4a449e18e322624215472b80c21caa4e8cadf129201cc04589d105110b9e3e782e7044d27462038291081122ce3c68434807322cc3998038938f2cbc73249998916289c52f493b99de1e72181ca57141e0c0a465c4f315cd229e4bf819b0b351a5e52884d50bc21a5a437c39310dd1cd639a8a569137074c0bd4899962a2b5243dcdbd0e0d21be2b389b883bf077c4cc47298f9a20b2356c7cd106d182e30586ad029a1ca242fc74f11fa11aa421c39915311fae53f82ad149d1ece2a388ae8f031e0453645a7959a169a3d5c42b0d8a16b23c0c7c70e311ca64b988830f560a520ddc1bb04d50dae1b587328e2f280c28b86430e2e2062370c5410ba11aee50186ba85f70ff417d46658cca1e044558a6e85f7013417d46d18682269235dc52d168d089e40782270a111a2645e851f0d1119160568b4c87bb38241ee4641938e25e44a0463982560492309c0bb13a118363c28da68b8b011c0be45af8bd20a522c7c78d038a0a04219807b03ee1102255c1c5078e1554219809a88372bc45274419917a1eca206c4bb14d6271c49e43418cd213b41a043d58f021faa1e7c15f16310e46399873f12e50e3e2958b6886d714ac45e889a8273057c09c43098a9e20aa117cd9b1b2228846d18d850c7e263a048c2830e7e186449c402f805e02420cec7c511d905b622989f5087905a631a888282430e441b5410b8cb600dc46540b98a46152a048ca59012227643cb409194b226b404880b9140618645bc40b984422b32048c091083e26b43f980b914ae296458089d9021605a405c8a570122042c52c848b144e28ac4d682c9143e2c045118a53055604841848aa307a209040e2840d083e106c3e689c113b21da43198985154e2b1c5bc844f02da087432286ab03d6001c12985ad15810486528856502420f443b4412191ee2de4309812082d32b34455854308320f443e68769158e2de40ce842b0a121a2c403851f14f904865a689da8217122c0488a59145602e452b81c5135a0b2423087cd1382294c08583b3081a106c52b87cd15da090405d8655073a0e3c10e8211079e1da455388d903d5042e528810b14b228ac04880b914ae122c5138abd135a0b2452883d111ee0aac1d984610f9a27043b4885f06c62de4492865b0866184c536838100be135444c8b3b0629042e47b8acd0a46152c1e887688173296405c89d90f2d03d660785ed181902e652c80b90442278205ccc6d066a024420f8c7f191229646cd87f90fe626944d68cfb1456385450f8a271602288c4ec8e81091602f40058a531976331c37a8a451bda04841b380f5038a0724667881319ba0c246eb810b18da0cd405e8cbb198e03d40e28ccf19ba29643fc87f3134a024420f8b0113b2204c0e4848b1d0228ac5118a27143e33ec4d6841b081a29140908367059237b400586f518fe32246cd8eab1c2a270431d8a5316122bb405d8623017236141ce838f086600b4252822f19e627a42798da70dfe13d4384816901760ecc32a8b090f9a1dcc2cc83d50b5a20ac421842a82d32f941c983950ebe330c66c84ab05c6363c46a8da30f7e37e47068a0b07c619041078e091bea1b846f0410b97f2042c2a382f317ca10641ca8a3108561d7c546863d0f3a0b8c0b483a70f0a369c37f4169951a1e741718785038a333c65d85f11bae09046cd8eab0c7605a440a88071b0a36c443743098f160c220b4cdd71b36369c46a87bf1bf2383427a870914160f8c320820f1c1237d46f087cd0a1215344fd808f152e36146c78a2113f22bf431c872881eb2964048841f16021fe43f989a509163a044ec8a2b1446289c50f8cfb135a2914090836701ea151c20c8169116e22ec21586290b021aaa0b4c9d914b22c04048841f0916))) (q (q (ReplayFast.packedGroup 6 0x10e4425840110e221a4265849883c700e4244808b125a0ef416283c700ee281c20b89c314a215943bd86eb0f9e078c50785470aca223450e804b0e661f5449e861d0219078e4868133951e0e1c480828b0e8e0a3c39982a3127a0a7c30e8551052a20f453e408b89120b1401c8a510aca1dec3758a270f9e270c1b18133144e12241b182c5138600e452885650ef61bac3e78a13011205b40458a99070e243444687330a8e24dc50e804b0c3a2dca099ca57038a05b421c808b070e24340998b1b12fe25f449c884b021a185c068840082671f3c48b892e81a3132c0bf408b8dd629443e789010e8e1ccc48b892e8113071c1024083838e0d9a039c107112e1982037c84f0a8e100445584d106d22af43aa80df0626153c3db4039807228ac1628489144e1f3c20b806f022e1cac03989c301060d141a4816308660fcc0e4891705aa029c2a88a8f05160a3c151829f07b61d6c366812f0851020e5848399141e151c3e78609070624341d883ad0186012c44a85d7157a1f54557831f0106071c0e282e68107245c21e816d089624bc534897912f61ccc00385eb15e901be01c8a2b058a1224507810f0a8e289c3e78417139a02240418a2b007202244e682c50912105c1a2834902c60a241f98291122e1024053890d00de07243c6843307020184398839d04061382037c7cf144e28ac1628489007202241a28289051e0a8c20b89cd0692245c053890d120a2a3c485806f09120b141a28347122e197c20b816307e60d244e681c50612114c50189fb0ed210fc14f81f9061a0cec093805b00c20d5449e81b102ee10cc3b888f301a101be1488409052604cc32f810f03c60b142448417139a0d241a28917014e242c482890d02c60fcc507810f0a8e114c50189fb13fe01bc04581ff025e0cec3ad867f053e18dc186869f00b608da0ffc0c3122e197c4e68a0f021e24f40d8897f0ee22c9437889b316d6131c215871d0981022e5018453139a245c053890d141e043c2a383810caa0e7425c86470aea1bc42938799158221fc20384c101160eba037c45306920d143c6806f0865078e49c892f13121904097897b14ea078c061878d164a1d6c37889b3053e07fc5b5408386c6182448683b107660eb402587d50fae22ac44a83690bae2af40418aaf045a100426880df0f6e20b44348287051e0e8c2c783310f9e112c22781150b962554399823d08d1172e48b892e8b1f111421e81c705cd10a6229893885cf065435482578eaa0a5211ec2ad04ad08b62a38895141e20e40b387330c3a24dc229816d088a071c4b242038116101a0ffc4ef0ecd078e4e683810caa26cc17340d18b96137a053ca0f021e151c02584570fb222ac0d580a6811327341628489141e043c2a387cf125a01dc1e3878d05120a4c09980890c12281c1c1890d073e012c3eb88ab06d2029c20084d101be20b2053c547112a283c41c876c81130f1c49689cd058a1224507810f0a8e10dc217834902c610cc0378a431312078c5768381121a115c53888ab1129020e0418089062501be1538a0f0a8e280c0f18381121a115422b887f050622ac4d287988073395451582c5091218ec6f68e15144e3aac3e78a5719a2144c0e28cfb00723614053892d00ee0ef41e38e650f1a14846eb8289052604cc037842f02c610cc03080250e6231ac19a80bd00161bdc25280d1140632ec0f18cc715da33745fc8cf305e627a453684f304620b8c6c7881b1b521efc37f8df909ea1c5470685ff14161c8c4af8e6b1cf213fc090899b0bba39dc7338e59041e38246fa8de114422bf42f88685067614cc0418089095d0346162802500c227343e78a4312720cec2998083011212ba037ca2b058a122405383c700ee281c3c68383073e0e7430483b1121a00e4144829302662a8c49689cd14ae071451387cf082e08b42f6845314061e1c22d83f107c212e40f184010502163c30b80810cee049c0f281e7127a07fc10180d1047a26040378a6903460c14214422d94560b1424480a7078e01dc503878d07060e7c304890d00720a241498133125a273452b81c5144e1f3c38b822d139a1f3c49c8af913120b9c4078617052a135c41587bb0a862b32342cc6b139a0d5449e82b712fe2f9456a45ed909e273449c892f0c2e100445584d1105a20ac06f8684845b114c3c384391072197c1f881e30b1e0a0419d808106aa24f40f28a4503cd078e03087310cea038c07381e2814f295c0e284890072273416287cf082e08b41a383450692058c14483f3122e0a3c14882a30812029c4868a8f0612114c5018769053e1544186808b00b6018429984330c7223cc2038285048e00d2053ca2b09120b141168347068a245c20b816307e60d245138a57038a00e43e785ed08a6280c21f8439107209ac05280a713fa15d42a1887711521f640d582e9146117b61628917082e0fcc4e687cf16f2262409786170ada0a9c030873116d627f42ba8543085622541d98aed073a2742043c917139a2b1c4c4864112f616d44d98226806b021c01a4309858a27345bc8989025e04942b6878d00c219d432a84e109b6203c184426b858a245c32f81630692273413582a701820184398867516d6136c30b866106aa21d2135c9170cbe0d241a28347139a10cc2b682ab025e191c566893d0af2248a116c91700722734515848914ae) (ReplayFast.packedGroup 6 0x15b431c8adf0b5213c42ed812f03aa1032043c17714ae0b144cc80d302c626bc4d987cd138a01bc32f81cf02ee295c0e280d3144626bc4d987cd138a01bc3b887650ec20a240438453087e10e441c884b04d607343d341cf920e0a240f18367045a2b1c49c822702ea04bc47c81cf15da1a24174424994a223dc4d9879a835f0d14155878d035d077e3e6877103be103432a812f024a1e32116c1c50f9a114c21f84391072212c1358a610f4d078e06181af11550736443879882ef0b144cc841701a6058c51189af143e26cc1f98347068a1f344e2806f0cbe07340e28177038a0b1420b87cd138a1dc4053890d120a077c184865513f603042b6812f081905de053890d120a0c242298a0313f610fc0fe81770b52129a0e6c9af13661f3403788ed00de034c0e682c5082e058c51189af143e26cc1a287cd138a197c50780a70512243448281e313321dc43b081df0976260c32a859b0c6e03043c6812f120619fa0f1cb25134a1d9c26382a083bf1f3441688350cba1a04126825f14d507361628163135e271432f80c30aea15e43b28b6b035f0aac30b843300c21cc417a867481a71f341628999138a01bc03a860906c6243421c883901a61f344cc8547021e0a8c11640d394ae111422989b3135e241c49c80890c2e034a044c733127e2c1c258406f858a26644e183490cbe01bc1fc808914ae111422981af135e0d24037808914ae214c4278038835f29443bd8565039a26bc09acb07026a18744bf893e826b29442b28409052a132c524840110ce296a01cc999058a0e641bf80c30e5611141b18453038a10e432f80390f9a0cdc497812f0c2e049414181e30a7a1ccc4d984c6811326bc2a382c5133201bc1fc834906c610e442789c30cbe04d458483b315322944575839b0ef615944318089134a05b4265817f096a12042df840910da077c0254135858a266403783f906920d8c21c8853109e270c32f8039026a29443bd8565011205b412487cb10da219c2288747021a18740d7424994a215943bd8547125e24e44c486170506132c0bf890f0812178c2f28253042a2644025826f143e29aa0f1c609086a24345b6878c83bf085449741af89be24fa09ac54713320d8c21c82c507321cac304837f121a030c05f804b06d20a7414082ab050613b2037c9af0f9a0d244cc8853109e0b144e18407069226641b18439058a151c0378a9900ea23e425b85bf075e0922037c5470f9a0d244cc83630872213c20b82c5138600e403781c7134a1dac21e816d09a2112c2278337125e26240978135121a1c1430484b7044a16e45694135809622542e885d7157a1f6414e821503be12bc277810d052a20b43db832906660cb419883b114a20ab447c8285130229a41bf822b035e04d43c6406f8a8e1f3421c8853109e105c162899913860d2401c81e314a21824486804b0fb20a74144810f11560a0c037836d054e134439b80df12061edc4a9882d02da1e3a203ca57088a114c19b892f1312185c57c864111560a0c268840900ea25ec3e689991386197c304890d136612e451184c70b6a101c399440994a21dec51244078a7a17a42eb4135826a055a0f1c7cd03c50fd64e68a4283f717540a5894e806b14cc01a828483eb07d40fd81e883fb07f40fc8126875f1f6402540398072289c52f43a384aa108a02dc05b06210b9e2638294857f083c33c8e0881f31bf407c42a388ae22aa08cc73b023212e444287f6854310ac27787d909810a4e497897b03610a462be86e2851f13ec21589bc839f0d2432382a70866073c092428d8c6e260a143c401057d09261d98063082e0c3211ec1c90eb908de4228a6a8407043c11c8282839b134c0bf811b121d01ee3b785290a56269a03bc1cd00f501d616287d0807301dc1a48075007229442b2877b0dd6289c3e78417058a0d1c0b189c3051a122420b807702c6270c1a382c5069201d401c8a51049201dc2a3834900722944259848902c6270c16285650ef61bac51387cf077a197c445808903c60fe416a823d0b0e080c486890b08ea252427880610bb610cc3ad812f0b52097c49e893904a627fc44942038a8e2af411b8202849309244968555014e018448682868493105c4e182c50f9e0fcc48b81e3014e0b542a88a8f04910a3652b81c5051a24b41de84310aaa0184145890d050d0a360e289c30f9e245c4f08453087e10e4144884b08562ba445687d5052a04342958b9085170a24215806114ae0b1422a85490a7a014c14a8a7d0432086c002883d050a00941ba84e0851318744bf893c850f2a3c56f8249853e0a2c14682a0847b0a9c26584331642126a11bc88d076611d2101c1ff125e166c229861d087e0a54124846c83ff1ed414a861d09bd078e47b89b30f3501de2448076811729442b2877b011504ce2a3842b0faa283c45a408b8d32196414184cb0a7216e40bf40778072294403b88eb0aca1dec3758a270f9e2134484808b14ae07143a18133125a24bc3c38439109618744e1893c82671f3c4e1836302da10e454a83f4811724244268a5111d615943bd86eb0a8e12cc22a810f141e10ac22b861d0506132c24c89c3103101de0f1803914ae022c1de82c509120f1c03b8a07125a105c4e18a510aca1dec3e781ff0dd629443e7890d026507fe52885650ef61bac3cf8733125e24f43c386170c3a)) (q (ReplayFast.packedGroup 6 0xe6e27685790ba10e5e0ae8a5286b30b1420b81aa83d3071410e81e885cf107c03182e7149902de529877b0ca602da19fc99914b10cce3368a58866331fc5298c6b0ca2244a196c92b13b2140a09ac8af026a22b2195c7c311d90a5e13e8296864b242422b4309864a087217ac08f00e10bbe2e28284833b0b0c0ce4047939e011a174c63107a9062e1208533006a04b409341898316062418642e7957e0c3a170ccc30de6337c31e409794a6194c04b42a589b2273434941a992a23992023ca530352011c55642a38a6a0a520c0c18114a50a8652888f7007d0a7e27f899b13320482045ca53094e194c0458a7514f1022e5298653094e022a14ec39f11990a4e48487b2837b06f45298650851732ec52b8cd10a2619ea144c39307da32244dc83950a2a2a3465d848f067e2cac2fa401d8032006c00e805884df24341d9879e84d7135c48742698ef20ff41f94265832a1f8a11bc841046d01d6244807484a70ccc1ac424d8802191a124c311010a0c3211dc7d9061908be2198a06845b24240d842238f962be2101c9c3122e05da0ffc4f50e11045e23e811683df185c48e893883c7275453a41df84ba00220e7c95512a2012a0e6c29906360c620d8c89502cd06be299832b04390676519828083271e341bf41778c3a25fc2cd416396f60cea09bc1b113f60a4a09ac7d90aa104664c7822f0c3e0bbc58b8afc81f7117c1dc800881a7217445288c2814f246c0ce40a18d6a198201cc039144e297a045ca750d2100e65158038810f23dc4e4406f941e179a029c7d9035500e6513803900a60f1c043834902c610dc2188433125a29443bd85650dd6270c15380d300de287c51180fb02fe1362043c039125a0ef402983c7078a0b144cc8a07010e0284528877b0aca1bac1de892d133226cc50f89ab1346288c483808b0bbe14a4053408b82fe1d4426585930a4601ec5c38282810f01bc528877b0aca1bac4cc8a57141e043c04381190e66022a07dc061058a105c2ef85290112166c586861d051629f448683230621034e50782030f8a1f5c1448856814f02242cd87870c3a10e404f40a1810e29443bd85650dd6287c4d589a314462e1c09a886900f5027e21589e70529022e52884b3021e15944d989ab120e2dd455a8283011618b42658408810f29443bd85650dd61004265817f0bbe1ccc043892f10da219c24c408790e221a424c406f94a21dec2b286eb139a1f3447b84d90b420a2452484b71056102411180890bc617940f7883b13f609944388a6b04d21302029c039078e0f144cc878d00de014c01c408394060fd2037c2c50e5610d2029c7cd139a0f141e3878d125a0b144cc84170cbe26cc1f88a1f1446241c0298349086e10c421982a700c21cc433a84db0f6e20b447c88ef0caa2bb448680a70516047408f80f7121e174c3b287610a86196414183670c2e2b9a029c3bd1366241c51189ab143e197c49689cd0f9a0a241e283c70f1a0b144cc80750c120e0c486839f0f4e12e441a842b039e10045c68617170e043c29e8b7904be295c3c384390096254c307876b0bae17a411d403980722664043806f1366287c4d789ab14460b144e18a510ef6159437583f90cbe020c0e280d3068a058c1a38137082e0b140b183f3068e0d140e289c314a21dec2b286eb07f2197c153806101f605dc0c989070856073c4868ae309c21f6418d832106460b84260829f0a6629f402e8439054a014c15680a1013d04de219856d0556073409785a909360684265842b120e0a0c2a185230a9a16244be8b49036e20fa069c1c506c605b42268439124a064c14a81371095020e16289c314a21dec2b286eb07f2197c52b808301a6058c07d8433039a077c48281ae83bf0b1420b80a681a729442b2877b14ae020c375816d13c224943e280d3099626941b341d594ae26944c1411987fe046441c41cf88aa27f429e82830e662e1a0bbca510ef61594375876913c21f3209bc3ff023324341c340fb858a058c11c8547138615943bd83f90cbe0a9c03080fb121a2b8c3ec839705061bbc1b340fb854e03ec30e861708560a0c45787c5087227944f040fb8936166c26d81ff00ba2232069ca510aca1dec25a84088073021c39582c513320fe4037865f00720d140b183470866240c15589b3135e26ac4d181cd01f615b409780d31446287c4d9865f0ee21d9408c890509750466483897f12f225f42d689fd08aa0a0c29e82e681a705dc2d4849b0fc2068421587cd01a60cdc2688829087e0a0c21c8367026e12b207dc03902c6021c3958433068a240c20b82c5135e26ac4d181cd1446287c4d9806f0cbe295c0e78a57082e1cac1628163068a288c4d189af143e240c21987710ec204644828a0f0976260c07d859a839f05dc0e78905120e06bc26389a51649073e0538a56839b166c097875b0cfe18dc55a41af94ae283c399871d0bcd05de1558907115504660538a5680730b144cc8087161226bc03789c30c1224341b1811907320dfc06189b3038a05b421c88390112241c44a85430071046620b82c51332270c304890d00de029c52b40d38f8223b2043c7cd04921f341628999138a01bc32f80d3068a058c1a389b3143e26bc511817714ae0714043890d120a2ba4184845313f610fc21c89070512077c0f181af023223e443b865515da1304060878d0fb2) (ReplayFast.packedGroup 6 0x3324379800b0dea09145158a2301f23a044d989a3135626bc52e88f7001e0b141e383f1078a196c117805f01fd003e1b58a5d11ee297c0e282ab001e04e41e784b102e618dc1ff856308a61aac55a840109020684103436b8b3200440b984530e2e14442c884d50f9a192c1b54599858a196c503822f153e017c07f40f994ba1e741d385571b3636142798da705c623543838d8f1b46295c52f81c51d5618ec38480f908c204fc72a8dd713821f342ff87bf1bf23834505895f168a39641078e091bea37844c78daf1b621c843f588410b5a10343388719128224b42bf40f99b0a03e22abcd9b0d7a1c045b084f2887b0f4c18641019c2a28ac52c4099820202644ca40f98c76148472a8e651d5603e46eb4371901a29f21a1c5cd0d45094e52b84610aad026e52c8a2b013505ce52f8489038a10f43668a9f03ea10ca04dc3b314be295c05d8a590eee091452e851319a232ec37686f708a21dec6368335017a33243798cfb13d20e9c11882e30f0a1af46cd8da711aa1c1c2cc859d0b2e3854584809b06922b2c6f68dd702e618ec3df87091bf2383450583e30686297c5658345068e2c241d98a5d038a3aac07283710ab2223c0f2822f033a086c3e689c100be3a04415825306c10d0e1c082c91431026e52c8a5f14ae1ddc52e8b09038a16642ce859701360aac1a186e112ba1c5c313885315991b861c282c91431026e52b809b076602ec400899906f9094e129847488a31144636877b14b10c9e193830888a311443bb8a5888a311441c98be3147a297c52c82f317f21c5456586e1145618e2370ca3d14be1c5452e8acb069211441798bf907660cd41c98be30b3a166437f8a5314b202ec2cb8a2b02e61b84072838105922862370c34507262f8c37083490b6629741c98be3038631fc64489b911ae1f341c746e18dc210ca0b9c62702e61c5a38aca59133211441798bf907262f8c2ce8599076602ec243860706fa1c5452e471793821ca452e47158592286237fc77b14b11b8e275850a8c730e641598aec89c30ecc31c408586b20b141d98063010a1382370c903111d1b6663f86510d111b2617089e88bd717ac2af44b38fe612ca07fc8bf0cea03fc52846c3853a0e0a238c44115a211c2198c3310be1021e52884d90ef6021c1508acc8787294447b87cd0e8e1a5c3d78294847b18dc3514233878608f20d2c1a5025a08ca35ec6ff1b36369a35dc91700891a8631781d48d3b08e4126469987260e52349c0b309791a4604a88888ba71f244be85d28d170b243fa87d08d1332244dc41f391561b8414141ed8732064a076ca5d0a1223e407641a383e607b40d1414d829a05542eb4685944e297a340c37d121a2b6233dc96f163e25b2211c547084519e666e8cf28ce326344c98a6a8cdb324c64a86c30d9229aa32ec91713b225ca32cc62b13aa1af4357417b868605ea2f4c11f0d5d108616284208b1f1b5c2c743e79976144c1f341fb89da07ea1b9c9d906e50d9613a85e9129d0d4e399894f06c9081e48b8733052a1f2456341538856054c14a41f18faa081c0f883528c932c8c3d0464794ba14ac3e688f7071e165442a816c8c7b141c2cd41f5963204ac0fa46398536293224dc49b14a5187e5138a5e845b151c116460f816602bc3d0419594ae151c0ca45f58c562d922f6c6d914bd05060a087588a4f1a8434e8ab480b70fbc20f805b0a4d16ae29585aa81b7079c0f5845301b5108616487968013108400445af960e25043d784bb112a16bc2eb45e59b3629fc38045d58bca24142eb45d392822bdc49e43398ce20ce22e5c9d91665035606a8be48b8b284450486cc8937136424d45ab8bbe22f45b745a9816602bc0658a0f013d03262668a1880e3303423d80c900e1168648685471439167e3ff82fe8adb0ef42b6447994a61dd423c411d8296175408e829489ef188427b44e395fe1922211c4e308461a7a2c2c0af0156294c43a858509ad164e27586b5080911b6494846c824f071409343258a8e283c192458f8d9e208c0de45898702243456c456d87fa15b22beca57094214fc507863510261fb414a87330faa25da2b6c2b51191153e15d82688a730f1c219453591d21ca2076c68b0e32023c076420d8a92151c106452791b60a12281c9d906b5082e01c83f914a50826105820889f7297c567844089ef294c32c849a84e305fc1388a3e86630e4c19843a591ca0e9452944e5816602c407a44df8a261d3c52b44db8aca14ac47b85df09b21dec2d544c7944e296225cc28309da1e22174c09d05d10d7e1af8c93017a0cd46368c6b15563252046c08d14b912de52e88f70f010a3e1478a5c81a7034c52e41cb9406072a259c91b06550fe615a83f885f70aec17d44b1838218e21c7c38f14b912be3448a5c891f1aec52e448794562962240c0b309c911b64278b5688d313dc52f423b921a08ea0e1c2c70fc9026e0e1809a85970b2c519423990a608e2110c853044111465368b5e8873008c00f81bc8863195c2d8406d8e660a543ea893480b304fc00e8a5700da0162214c1c708a627bc21e4423838e10e44f8843a869b18741a6440d93f627fc53544098f9a0cda198c8c1066101ee03d8a50862f0c545438316880f270c04443ff89aa167c41742e98c620ba4498897287eb08640d28156875f121c1d88386873f02cc05789d914c9))))) (q (q (q (ReplayFast.packedGroup 6 0x18d40d680ad120a05c20d6c0f70bd1056638b8b63144e297c15385610cf610cc3fc8093013a18d44ec866b0df615e414584ed009e13443578a53035a084c0958159030519ee2b089d9145626642bc84ed0e2900ae3ea802b0cf5173e27885ce8ac31fe42b08a508e2f2d8c51589990de21bbc3b589a5159a1c5c5b189a5054e1bc43778acd0ed618d44ec8a2714be19ac1a3834508661c745b184ed13491c7635786a30f061d9c3c48a5114a6013c0d687108e2f1c5c2b08a508e2f2764276871586da10843044711924e04ac51c410394a621d414a84d702051c1e14183011495025e5298775012d1bfe14e83808c033644300466381d620c2035c2bb07321b82034c06b00d2198a370c48903251ab601c81c314a5073620f8063076607320ecc1d914b1110e3a68c9519262fe422186ac82030ff408046cd87261b6463646cb8ca22c2c39645bd98fe16f22c7c58f0e591b262b98d9b1b450c3e1898ac5061d1af6528856514911ace329864c8d5b1d3402b84708d3716b416c44e1802e005440084e087270e4c4dc875f148e1a62338c72d170119a6508846112e9198614a87331501193e5b38a2f05c6192e28985f68c932fe42b483ba8c8f26e446782f28c432b9452846138e5a233c23946078a7a22c22e7c0630d4507663bd81d88b0322ec2c087aa8b0719a45b243b994a627341dc432f922a1dec2e741af835e0cbc299430993d2155a0d7c309035d12c625886f285870b0c2c182808c071a6439643b989a20ee2028c0510c9d17de667872c8be322dc2d6803d0d96193a2f7ca5719a2144c66c893a85e70bcc4dc875f148e2c2a2dec39519121d7c36c8c6d161516c60c88a5c8b43294c635865110dd1676238874d18da19420c8c7cd140622640c843ab8dda0eaa2ccc7f90c910ba605482e885630e5415845739b7e1efa2b3cdbf0fa515066df87068a2b1e1435e450d8f0a36a2279c4f30d7913de2798da889c733c43ce42e399e20b8a1afc35f198d12e61af8cc880170d7c00540bd817a331a258c0bd1991120605e800a874b0e942f74473874a17c2238c3a519890e4e1c9856687db0e4c1f642f385e6159a237c09d015202944ec85a4879327341e4410b91ba042a145c8ab097108f61458a5c84230acc10840ff82be03fa0a1c143047911b61d985a088d7289c52f443d88e2297a21ac5410de21b6a0a0c1c102810ffe3f9846c814f213c053428f89ae20a4412828e8793188439987cd1406250a1dcca530eea13da1d5c6f50d9220421cbca5719a2144c37b439585e60fb21b5ca5719a2144c33c43658a8e283c541436186da0e02081c10314a50d2e01c83968643303c2fb8c0c84e3294447b8270863f29ec52940f388c618c435580f307550c76542868c84bb2434470839905760e02004c25d0772002218dc1c9111d0c4615d843485db276423142eb816202ac53842df825e023c388857285a322ac44a429f86ca12ea145ca03156509fe427850c84f3297c4288a0d08d109ce2a389091151094e27687a88343295c36f8738833306640d0859a844f1ebc113425190ca297a118cb431b36180a108c3990c25083e4248795052905ee48b85b082e709fc13c827704e61acc53a869a827325e4168410b853a23dc2de8a508207138c3304101857612241f940ff878e2c6207ec89709d61aba04dc9cd02ed026618b8b55062901463a5821f14ad00761e085ec801f091452c8777001e0074732845101362f8c1c983ed017a33243798cd114ae08c43ce800b0dea0e9c2ab863f1b3633ec17187851b4e36f438389990ec237b4080877b18da2bbc7558a5d1bae18ec3df87091bf2383450583e300a2026421c8e5506c214844af8e810e4639ac1fe8e790ab60a7c63f85dd072a39dc28a8e67051603fc72c40999456266452f8a5d05660714755832106460c6c1f78533055a0d8448b8e811366268c4d5890705be23dc06d86ad1532023c26684d506921e645c6828280a3114404d8be307260fb405e8cc90de6334452b8a590eee08c43ce800b0dea0e9c2ab800f0c7e366c67d82e30f0a369c6de87071bda266452e863b0e12375c3df8df91c1a040450583e3048a0074755810314b228ac4cc8a5f001e0ecc52e8a570eee091404d8aef0ef631b40808ded19f63344228823105c60074159863b0c7e366c5f1839307da02f466486f30f3a1e146d38dbd1bae1efc6fc8e0d1416002c37a83a70aae1c1c38483e300a202641fe810b07fa0acc1d98a5f018e03f406283110aaa0fac013817305d6226a085c60707020d1454f82ed02f6042a081ce8106c103fe302834a8133297431d8dd70766399452b8a5f038a2f8c1c98eab1caa0d84290891712be3a043928e6b129239e463f829f0b960e542ee8e771cce39641078e091bea378430287cd11ee036c145808f0a2a1e94235842b071e191c57583c7078a196a028ca5d1332297c0e28eab055a086c1b089171d02268c4d585cb11ee036c2b1808f0f4a2e3420087a2803b266452b8a5f038a118409f8a2b07660b04159801d013201441d980fd00be040c30382530865014623a831b01fe0fbc02c85330d9a0144128825b0422238c1e4847281ff295c23081c5063e0c7418d846f04b6016207cc3d10879003e52c8cfb0ec626646f6810114ae297c3bb8cd108a208c43bf877301362f8c1c983ed017a) (q (ReplayFast.packedGroup 6 0x138e49d864b09c5044e4fa81128c07294c63586510c0512de21584b6807b00f434d46199cb613fa2fec5211cf1015e2fe86190c8e015c1cb46558a42139a30cc23f0bfb333c66c8a57145e217c32745f987da1b322e9c4b90de514d65828e810a6904ce484884d026516d61ab82948b5f3a042fe458f833e212a2c0c3990705158673c85dc864b216c19243898bba104c2b042b987320ae41c443a98c220ea228dc3b91bc2146a2b0c3b9024114fe6fa80ad0ccd0ac617988cf056114d620c8e79024214b62fe83b88a3737d42fe89b11cf2132672c84c8875338241d4446788ce1c9227fc4671cd9139e4af87248993257c73644c19bf6383a242cdf90e1d12066fc8e0e88e31bb437b445f89021bd2005c00b0de9106675586dc88273aac27f43b99d56266a1c5c08f07150cae1958a5c83eb146c38341c1838207d21d2c8b70b01077e24281de864f024c1dc41af864e06ba0e6c2b303990cbe1978a508413082452b4397870a0e9207fc1c901fd0e161c984708673259c4b484c080d72974035833885630ac44dc433987fe1fe4143826280d701ac3cb89d884b30bcc63689c3157108f65c283848323245c4dd89d30fb503de27a870c80d701ac24480f680d7064452e8a0304421f344e08259122e0ffc0358a23060202442bc87f90f5a1664215852d0a7a123c11e885511de23d438285ae832329743e68a030176270452083ff0c32088451588ab049a0c04195859880d70644035432b917a14b4247823d10aa1b0a18cc62505050a4616983188013121422f800884f31324145423580160e5a0dec58f15f9033636786d7019906864ec816882cb008c0108a7e815b02ac0568a4e827302cc0658a4e8037006400d8a7e82271b5413c406b80d603de5138a5e819b29cc0de406b80d607140358a5d14ae068419c8917038e280c0668547022627041ff87350cc222ac385820481d703dc075882a824b274c4dd8138821710e423d41019196383204cc413077a0402035ca5d13820ffc03584e704420eda035ca5d00d6026206bc2c90ca90336273856081330ffc3e68a03122e27040b2851116f2174c2fc86410c32158404980d7019a169c4eb8945128e287c4bd852d0f9a280c440853d107e1d4c2da84bb0d5208d4025406b94a229740358a5114ba0a4420c809880d703ac07b87cd1406042c3568125078a0f1c29c878d00d61b0c419412584162704520866307fe1864195410b8f9a23a429a40998d5a0b1404c87cd140624b41e283c70a72100c56386e108561ccc47c852d0479026616287cd140627045208259122e1e841ff8a23025e1864215852d091e14f445581250132165442a88f511de042c2d7441994ba23a43e68a03109a10640b2453581ee03ac4e087f5106d0a4652e8a570dbe1f345018a51141e14fc0b280f701d60a4435682c50a6a24b41e283c70a722b1c3c6868112a6260a29ac7cd04162704331833907fe0cae06f828685231f3450188e9052214d4496832b13821aa604880df106d14d610587f5138214d229fca570dbe14fc39e86a88cc703dc331410182ba04020c9c2b303251a1e04a8432832329740c8467b8e660dca323cb67047d18561188de08c173224323411394ae283c089432b8fe2216c19545f9815a02c43a0426199a2098452b4407922e101a2f4cdd915b911764c78566876f1f3455b41df88ba0edc0ef45a38c1a0ba226acd8f09a909863a682608ad71d345b345618442093229bc2af14fd13de5138a5e89ab1434364447793c6297a221ca57003215aa197c09d01460cba1d1c5bd18fe2fe45288be30ad20eec221437b8d6a18521acca5719a2144c2fc42e995ba234c2b9426b8a26262a130ccd9047f144c51742379976193a0f9ca53139a285443a826b052906b62c9809e82e30e8c52b416b959a28620acc37b1c29046e6c784f6805728ac5138a5f143e288c4cc8b6313b218d4507871702b20d9408d802b09e2245c305888312e62cd438f829504c205ac0a8874502aa25ac3ec8973084225e425d890502e2159413787bd062a08dc343417194a2026422a85d70692030c2ba88ab0d860f5417489330b2902661d980bb15da2bac14e854c8057288c1b28a0f0c6a27645b18a1f0cd61abc0cf81b70056288c50f8098805705c449581f3115624143d4815500560a520b8c1b7033e220c4b9823f052a098440f887c8133283c31a83b306ca19ac4ec86af033e2d8c52e80991256146c20088ab0a6e027a04cca0f0c6a19ac4ec86af036e067c4b5888312e608fc3ec829504c2055453585b5120a168c11b84210131046e511871706ca283c31a89d90cd606b452e85e90cd6276431a8a23143e05644cc871706ca046c1d9817108ee29740d687ef141e03ac26a896b0fb20d642b082c9162219543e6882a8bd31abc0db81090d8a13544b9826114ba16d43e688328ac319ac56144d5935a267c3db411b8c6a2764335854709d603f43578905036e046c36285db14d615d4130851b156911de06180bb0a8e13ac2ed811b0d5d05c6528817111ee29720b8ca23143e294426a866b13b218d40d68a0f0ac225ac4b987d902e213c426a84210a5211dc236831514ba211c3e6883282e3288c38b83650c6a19ac4ec86af036e283c0d68a5109aa15844b98261143e05c452e4561935a267c41741718d8a29ac08d866b13b2) (ReplayFast.packedGroup 6 0xade0ba859c85631de42b642a5909a2baa14dc3bd04150a4649288d684e31314274859e846f192c52e413b82760a0a114c3b30566193c54c841f00c60d3c14d829082b721340ad40b5922a02d2112c32f0801056e2bf815b15d5084e34c869d18d906fe6498c95145206fa0eccd9b0b45072e278823a834713b41b44175856217e20b8cbe314a22fe42b4847281b308dc42c80cc80bb017406c81c5038e1e4a09dc62f0a09036652c8a2714bd017602e8a5f144e2962069ca530c2e0ada043c13b010d02b652f8a09123227d4428846880bb294402e85b0807702b401d40c992fe072a02ec48b00b902e65be84c0810f04b41fa405d94a2297447b87cd0426021c05c8087042629443718a59144e034c06482c901b20ecc230841f028e095403184e100ba05c4221866f152e0924493872f034503660ba8349068e1fe43f982c90766294452e88f70f9a27042b289a903b21fe43f9866b14ba08e406c828309d6162a0ecc00f040a152c229876908ee017c07c40c994b2084c043866b14a2289c52e88f70f9a27041148349044e114c54d8ac2817324b406487690afe02e20bac6230892056e06280c70781034e043821314a21b8c52c8a271caa297431d88f70f9a375c28989c117c60fb465d86cd017a36145fc83a30ad215945158b131c2a1bf41388d9b0c8a05d41a48ded01a6036466885ef19b213cc56b84f5044a09c40ad89b31d01056e65d86e30746294452c82710aca19140ba834901b2334466c82130a2633ec5178ded14ba18ec6eb8d8517c60fb436680bd16261bf42f784f309ea1c2447b87cd071e1fe43f98a271caa27040ad8adb18da1ccc26c84990c7a0762112cc7f0bb20eec5c086610fd2282c1128e81077a1da437d42258c761c242ff84e71b3636146c78da308320484152851a82eb294452c85650c8a09c43fc8a5d010e084c23088f70f9a27043c381190f5e14444ed829508561004112859502ea1644102415b94ba28ac70a85ff1bae361426a8d8f10b218ec65d83491bda1fa40ad8a0b06b22a4c6f08df50a4226c42738e59083213fc09085fd0a5909c652c8a5d14a2021c1098a2711ee1f344e082290692089c2298a9b0fb62762109ca5914ba0ba4528415b94ba23dc3e68565047203244e08acd0c4a1bcc06cca5d11ee1f341c785630cd608e42b287f3159a26943128213167212dc37b87a280bb08cc52e89c1047203240ad80d9045213741a384331002249c02e415b94ba08e432d8063076623dc3e682c90fea2b341178aeb0c4a056c02e838f09ba09c2114ca5d0f9a270427d84530f5e08a42884271918a20ca08cca5d117a1b7a043cdd71b0a2f8c1f68cbb0d9a02f4382836b0dfa1b8c13883a30bde13cc27a8a5914ba28ac70a8cd119b218ec528839714ae144c48b85cb19f628bc6c784d50e1a366c6d1808714a2296452e82711bae36145f183ed19761b3405e870506d61bf437183a30bde13cc27a863b19a2336452b8513057a33ec51784d50e1a363c2868a2b1c2a15a45fc83970a42399401c8ded1caa31b42ff84730231021e7408879010e37846368adb0ce10af652c82711b0a1c145158e1517f20e5c6f68cfb07110a9663f8a510ad2334452b8be30c0a263c0b28139097a1a0463683e684e329741cb870514b21b8c2668a5111ee245c4ec866b0b962b0c50f8a230ff2159400787470d2e0af453e8ab5101618c401f824c810f19ac4ec8a5111ee245c4e084d90ef6021c30b86310a0a0a9425f876b04e113361d98a5d072e1c1452c86e3058a133452888f7122e172c2b2800f0e8e1a5c4fc8a7c899b1c143718a5d07fe294447b87cd072e245c4e08a5913b219ac2e585651446003c2b186e90e8e1a5c3238733052a287c4d98a050b3622442838620871314847328a5d0c76375c5f183ed197602f41b589e914ae144c66885f91986336451784d50fd21b3437e84f309ea1c2450583e30e4614dc6f08df513622a8473c83890dba395472c4397944e296208cc72302310ba617487f9072d0ba64e084cc8233366c2908e6505d204643f486ec899b036426683968e0b00ac52c46ed941637845828df51cf226c437683888df71ebc25b46b18d62187432982a48def04bc564422994ba23dc3e689c10f4e20d4215822912b61652064c8f7123e24841418acd01911bd61c7809e8de702bc0758576874729442b48bf917c6330c15883a2870b31b41c28cbb00ad1bb672c86dc8dd7276459946e394b2294c52882b70c2e021c52e46df8a56165236ece650a4221ca36bc4b714b91b562b282048d0f08cc34346cf97c62fe432486128d3b29442b2877b0dd50e5e52b83ff0d9e1a72066ccbb18d60e4c6618a53072e0dbc066464f8566025411740cd945e23f465d864f145e137c06646cf934a0c0a08ccd9b05c6218408c45e18bc21ad437146cd817a117a364c4f1049119862d1866115b91b166f083590c091aa629e85d68d37071c0e289828d03276432b8a5111ee292432645379b1e366c6d185368ce332ec549898f02ca04e43384647909203cc200809e85d32b74174816500362c5c51742f985f2299a301cc7f0c0517665f1864714a114de65d8be314a2263c08c8139066217643f385368ce312f41ac464997c61924528466389e21692330ccbb02ca006c09c8b17097a19c2325c8a50529191e5fc85690661))) (q (q (ReplayFast.packedGroup 6 0x294452e800f141e016c03d8063144e0ecc01e82af00ba107c11482e708ea03e402983db06460d8c1a485e714fa02da017ca59133201ec01e805b14a6297452c8a27076604b4017407b801e297401e82af13b22964335863500b6173c1d9805d122e294403d803d00b6297415789d9001e296433587ed0856283c31a83b30686299c34d827f109607544cc815a80f72d4c55a804516c61f6418a83230686299c5118131134a0b7436a405b94ba00f4157800f122e294452c8565141e08e402d89c30ef6043c34e842b04fe0a0c265817f0bbe034a02dc00f007a0abc52e8a5902ae016c529807b1cca00f409e841f001e29442b282250a7616ac27881a5079a0c320abca51121a11b45b98ad880b7003c52c8a5d14a2276433587ed047205c401e8bf914ba366c52c8c7f0c92003c33589d90fda2f8c1f684ff197602f4528856902ea0b8436684390ad6138c1d38557055e14745138dd700ba18fc2908c6d0512168c07b8ded19f6016a096c05d0d0e2a641c68233027a077c1608095025a007c011872f06fa13d432d83c106c611641e583d707b6055c13d822b05ca0b4c570403d94b228ac01e418f8ad60432068c9fb05b100f64ec8a5d122e00f40078a59021e197c52882390b4d02e6528800f0472287c087877b0cbe283c48b863516c6277448a813b0a52034201eca530172297c01e805d14ba0ecc11f848b045200be007891700ba01143ec8053062e06240c782db15320d2401782d705aa05f2114c687046608a211fc03d0766003c48b805d13b218d452c866b0b9e08fc52e805d007a003c52c866b0fde276431a85cf14a208e41d98a0f122e11d419183ef055a29f4399862506e61f5c1a08282847f011415082f0821b08fc08642a18fb20ab427e410d8bee0b8a05cca2714b1016e1f68cbb017a05d417089e91c2a0c64248867c807b29740078547141e02e4732891714a229642b28a230472175402d890d08da0db41378a3515b2178c39987d50fae258c08686250506037c3ed8191137e2444206803c80b7296415080b91cca107c02e805b055a0892150ca51001e08e42b28a0f0172399448b805d13b219ac32283410fbe13c417c847506460fbc156873314fa0a841b943198b461fa450583e30cce37d44d8848b09910896528800f0a8e15942ea8a23141e245c33586450e660dcc3ec87d5061a0a542788abd0cb21ea44a6889d081a08943ee42f9801e27641a0866b14a208e42b2890d04de2b644ef82a18fae0c62112c74905b107360b2801b162d02e605c846b14b102e652c807b14a2003c0878a5d0cbe270c34e877b0aca245c515849f141e034c0598449069202e20b8c65f141e245c28187df085613b413f813a81a71a740bb8089013e21a44388224817329744e1891714a205dc11b88f680f701ec27b8a5880f737b452c8a511456385403d848b14ba18ec6eb8be318da2b6c1f684ff197602f45fc856902ea0b843668cfb13d220441c2855703b2130203dca2714b101664ec82f8807f1fa405c863b0909007626985e0801f003c52e80ad14b1003e52c8a2b14b22974528891701a62f8c1f684ff197602f41b586cd19a2295c289800f007e14141d38a590aae297402e863b076601646cd8a5111ee27046eb891719f637b451389991602288c50f801d0b4628bc3dc839318da1dec26c89d90542169c1558b870d22030c03d40d394a6034c32f877b09b20a842d389d8807f29645158a5114b2297402e88f7122e00fc35e869d13b210c41978370807f29644cc8a2714ae13fc52e8a5119f638545f183ed197602f41b586cd0a2633445fc856902ea1ee449d83a70aae366c01f860d1bae168c02e863f0a4231b40b88afd0cfa0e24333863b14ee141c4d88ded1be9016652b8255038a11840e68058803b295c0e28e15001e017404a84f509823994119801c8a0f385450583e30991141667d89e8807f32ec5f18a510ad22fe40ba87b90a2633ec517400f94b227643cb805d102a205c335891714a2297401f8a591382289c02e89d90f2e205c406881514ba14143f987f9001d00fe52980d30ef600fc2d3400f93b229442b2800f02fe00fc2dd45058cd6276448b8a510aca1be43228a7d0c56066435544c988ce0f9c09083b90832395426444ff94b229443bb866b0dd21b9c48b86e513b2169a27ac013018a1a42274ca510ade19cc4ec84ed0bea15da260ce5501ee1302273c06f052913864ec8a51122e2ccc1cf8576898317fc26044dd8b960a52266c5df0d5113163008614871318ec1c444c18fd2282c06644bf8b8612fa066ce550a420332196c32d080112fe2e08454896f10ac36083a4867b282c582872707ce04841dc833d0831126670a8b7f154112166ec8666869b294c43a834d052911ce2c3813a883b39dc20e413b934a04ea224c05d05662944524826f089111a652e80b1016609bc11b844991f20e1a066c7230a69015e65d8057019904ce05780cb0265110e2de83950c15107673d85dc882739e420944199cf216ba1face590da50f9e7408418874721ec242439790f61c221c7c5410e110e262a0870c856f1d3458942318462159a02bc2b700ad064e1cc819281b30adc06c4385870a294a089c11314bd07d64d281f486d31b3c2ec434f88221baa197c77b0d610c9e3358a5885d3184c19841df883a077a15ec0a3064d) (ReplayFast.packedGroup 6 0x1ce03987e28173199c05c822882c7295c2a381290736125a0adc44b08b6131c2204157938605da09fc73302ee058c2cd413994ae283c23281d48253295c2a3839b03a904664ec858c81b3042441540c58a92151c52b8461041101463998875052a18ac028409991d21b0a04ac6b501d6101203fca5d083629fc45e880f0d1a114c17a407b94ae118409f406d8c6a03f4538406b93b2056a034c593093a0d9201bc037045d016e1798c7f0ca204e2029c29d14ba1f341134045809e294c1208179147500de0358a58804f009c5138a58804f003c01383bd00ba0aec52c8a5113b229740228349068a0d1c01b84110562294c05b877b15f6014c52e8a5314a229643bd8afb016e1da436b405394ae283c31a8a71091a13c411d806f0521011652e89d900ba29640078027077a19ac1b1846107ae0f6c52b8635008a02643ef86ab09e2295c31a800f00ba0aec211830d033e055a022c00f077a0d8c2308a5707b60f5c4ec805d057619ac48b8a5114a602dc4e1829b0aca03643ef816d09e20224137830c806f017414d800e804f2964513807f004e016c52c807f018a009c117805314a202dc04a82ab006e19ac4ec8a5d14a215c43fe88eb04e20a0c291855c806f385452e88210c76375c67d8be307da32ec05e85f905c227a41d585571bda07fc6cd8c7f1cca148452b8cd10a261ee451785a30fd2282c1f187231caa2c141448827136237d4114821306b1009e48b807f0b96296433589d9018a29741a2834900a60ecc007805d057633ec528802714562962013c037141e08e4022863516c60684538806d0cba1f6411b80d90b9e08ec29584a3062a01ec1f283df07d6009c061865b05ae04a4155867f050601a451182b4806f385411789170b96297421589d90c76375c5f183ed197602f42fc82e113d20eac2ab8ded03fe0d1c1a283491b363994007805d057614845288a5719a2144c0e287b9145e168c3f48a0b07c61c8c08c8afd0c0600dc04a826901fe009c31b87cf0e32114c1a185c51095046670a8a5d0c76375c6cd8e650a4208a46fa849913620a2472a8826818f23dc11b40c580fe014c1d9800f00ba0aec52c8a5114ba245c4ec866b049608bc48b807f0b9629643358a5d0c76375c528800f00ba0aec2b28053076633ec5f183ed197602f42fc82e113d20eac2ab8d9b1cca148428981c51caa03145158a58818b385454c837d053a031c0628ded0aaa07fc1b1816d0bfe2844391839f0f9a046414a88d7016e2d4c72a822f122e18ec5f183ed197602f42fc82e113d231fc2908cd10f7228bc2d187e914162c141448827136237d411483590d3227045bc8c6d0d060f0a125ca57141e011431a87d90a1e1fbc2e7824b061a0c5454c82d3004d092e52e884d14a223ac07bc0b1016608da029ccfb00fe296416a80f713b219ac515805314ae1e4c5b186d081ef296403f891713b219ac51582db05e2092a029c22f0a4239945f183ed197602f42fc82e113d229442b48bf918fe192402b8d9b1bae168c1d5855714ba18ec07b8ded0fd2385450583e30e46245c2e583490a26014c059823711ed014e5f183ed045e32ec05e85f905c227a4528856917f231fc32480570b461fa4505891713b2399429082f119a2176472a8afd160a08a4029424b8496295a16dca5d14a2159416a800f00ba0aec05984cd08d213a445088a30659092e52e8a23122e172c33589d914a2159416a8733052a01b455a8a11140a18c43c38b07124a26fc125840081b3071c0e2857c812b003c02e8a9f166101fe52c8a5d01b2003c02e82bb010a0ecc01c820b0696252452983c5078e0254481865b050210cc58e807f0e5e0b6a15aca510ef6132c50f8529084d042e0a0843281b329645138a5114b2003c02e84170aca0aec06c810a8397229c34f410b941e245c52889d913e613840e58b7481b333ec5f183ed045e32ec05e8a510ad22fe40ba82e113d2366c52e8a59001e00e46368adb01b2183472a8a5310b20eac2ab863b1cca14841ac867d055a0e246eb822902160e8439182b51456296215ace15141637b45828052806f003c24483c5078e00da115cb05045508be52885b0806f017400782b5140e08bc54f803685ab29442b286448497294412984ed1126092c20242c794562962156c67d05590b066cd85a2855b11745b0823085430e5c469838e81f7120c20a80fa82e331fc0b84179955205e2115c413104e08aa078c4eb01e21ea2148c9170cf50a26209822b883a08aa029c4131bea014c090427b98fe17e4344829117c908fe1ee8ded1be908ae1dc8121867e0482108c489042108a633e84c516c2199a112c2c703bf27641538663117d07362bd822c837b18dc35541ad8c722fe201fc653035900ee3f4803b007d06962eb817f910216d20b8ca5318d61b2a0adc3bf0d4e0d7435f413d9bae13544308dd714ba1fa4240853f0a3904e6585818e8143028452940c9922e0322098c1d90fd20cf2050c4d7014104b632b89d906b5042e31d8a7681a70eec5fc872d02160ba2043c087050902e60b28139039a06f203dc63500ba003c15a886b0a1d016e19387ee80a70ee44d88a550ac1002e25c800a807b110c25c402f8c3a17c2007c00f05660172007c00f09ee2962007c00f14562962007ca591332297402d83b300f6018c52c802f001e288c05c400f94b2)) (q (ReplayFast.packedGroup 6 0x96c07d4137838a0b5431940698f16013e136800e808b0d24128403385c20eac184403180620d141888a5880630aec013c25d06f2009c05d854714ba08242d48a0f14b21e341558bf90c7637b467d81c9018605641bb803306ea01a46c2803104ba0de4013854714ba08243c682ab018229640e480c300661554027803306f2009c060855504ba29742d48a0f0a8e29640e480c306ee0dd409b80930556009c52c8a5d00de1f640a28039082e2b7c566867314a613bc17f87590256061c02241458146024c02c4137826e024c1558a5900722b343398a5313822c8c3ac82dd122e0a5431b81ca826f27641a0404f826e013c03787d7134a0642027c5a914b2013c3bc89d90cd60512027ca0f14b2294c096803e8063288c1ff81a3006e04dc0d980930ff219cc0188a5d055616a41ff81a300de1f6433987f901260aac0c4823709da1e24529804f0e2100c6591829503c60a5431682af072a00dc65d80bd08be12946cd82ab1bae2974119812b1cca00c412c869f05c22bcc4f4841b0bca074a0f1ca5309a227143b084b483a72b5c56e82f883470a8c31a89d90b0626920c8c519050504de1558a59006e0ffc12689a5026e08120a2c635141e151c35587ed052a067c541869f0de205141c8406986f2009c52e8a59018200cc0d1855500f201a41058a530de2064402c89a483470de40138a5904ba030c0e482ab034606cc3788acd0f2e27620c8ca59041619ac2c98a0f04fe0844215415594a6164c3788547041216a4507871b02aa04e43eb811304fe01bc48588bb085621d40f1819b063d05562768253080a055443a4031959a270448b8191114e287c018829483670ffc52c8a230a8e08242d482ab040a0a8c09b824d159a0c045918a1f141e1f3448b87970322074c39b81b30976103456341d38c5a25842734137848a288c5078547086a0e2c06d87cd1382245c09b8453085e074c320894112f629d4529875702820a3209bc88f05be294c3b8813681b7245c06d42a386ca18d44ec866b06821aac3f78283033e0a8a0d1c25d006e2c9c1ff80590499015e63f83bb00ad0486391830d0832068c09041c986f20aec1a2802703921e3215dc61f14b109c60e4843284bb0d241284113941e115a034c61f069201e45298a5d0072194c1cc82bb00d2030c12e88e70a8e15d42bc8a0f0c6a16242d483650b260bac22b8a71033619344ac83d480d3297430f8349068a01e452980390ca6044c05d878d0556084403441138c3e297403c8a5300720d2432983990576044c5158aed0a8e283c0d889ab130d01a62a38653141e16a41b2803f00d214640aa827f04e108464d589868227243446f838080f3296452e811300f20aec1cc827315da1a141e385390f1a079c0e18589035213c43eb86650fbd044e15d839904e62bb42a38a5d10aa084417382a9017e0a6c0d48a590736044a173c01107f20aec1fe82810ef20aac4648a5913b219ac5b18341122e0a0c178851f086908461a282e714b1004613983990576003400881e7018209a4185838083470b541dc411585aa297c10884890576296408a8a53062a0f141e3855503da0aa4087832511ce242414181a2862b297c10881150912296415d83990cd6297421d802e82170b54085422b85aa08aa188ca2714bd0a2616a828882630b54098430d85aa0f9a17ec2d50a0d033616a80cc85f30b5426042f585aa11da177c2d508790ba616a85ec85cf289c52f42e585aa13ea171c2d51535085616a844484030b5450b41f985aa26120ddc2d506c5059e16a843e82670b54220412985aa10ea08bc2d5089900be52c8a53007228440178039136a151c1cd8383018628d44ec8987021e10040b3402f826600ba08aca5f0912045c52c821105760e64515824105360ebc1c183870aaa285c061890d075a19ac1fc8a5d087605b42258a0f0a8e0db42eb804b0fb204542448a5914560aec1cc8387121a08442a3804b07361f341c180c30bae28d414d82fd0a9e00044d289a3135e1ebc49c894102ce085420084950c35045618389d9081629a408a86350fae04a435581f9040206ea16ec3c702810b6e1f684b106d617e405e803719750b5e29e820885ab289c52c41358a7a22f409a42d39bda18ec1f442b5946e295a116c57b04590ac61658432814f0c044db80a6853b22ac5378282853709b40068013017e0c420bbc91702ed0a4e529877b093508b652b819504590a4652e88b90b8d02e643080b8851729746eb863b075109ce5158a5884e3094c14142438ab20a120cbc629032e1a7c0cf819b0d56267449b41e782c2030445f41e383c61aca0aec3fb0485011e397824102ba011c120815d0ab60bba03ec12f1482270201ac0bf00fa10cc0568a5c803f006400f80210069042e01b824114be12240f38a170aaa042a0f3ca5f01020d1c05f807703ce07dc21e426d8912009a133c42b063a0a520c0ca53034e0602017ca0f109a294c484829304e62d3c3268593005e26744258267142900be31a864d0b2609b44ea8947005e212a05cccbb0171036607586a5023e03620c0c553030109be0f7828281a72fe4069424b8a8e0b444d28264847714042ca42378ff2231a06bc7b701ae20aa109cacd0425089e1a4884d070502a652b80a90d41084e3d8828a841322dc482845483530e640d0c2b313ed05e60d489170b35) (ReplayFast.packedGroup 6 0x5ec16489c3048a2bec52e833f0c7637b450f8a231c2a395412a80bb1bae1614215855715da018c1d981ff11f203a40708aeb0bfe1f342848be5020a27ec2d085490422082422a8131094e173473283390d5d0056016807f001e006c584801f09d601fc19f802d001e00a452b801b002a296401d806d0056366c00e8e6505ea0a9c33589d902f602bc50d8631053a1fca00fc07f067e00b4007802914ae006c00a803714b200ec52e820300da00ac6cd801d1cca0bd40a38071003e011433589d902f60b244e18917038a04fc215805508aa0634062401d80e2297401d820300da293c01b802919762fe41ca80bd06d6334452b851308e201fc67d89e9074e375c007801b0732296433589d902f60cfc31d8ded1c2a1c0417c8add0b462b5c108899705e620346358a7d009a1ad4275850b0be600740774071805600ec036802914ae00b452c801f068a19ac4ec817b067e287c5118917001e0304061878d015a0d4c15585270ba2150c566402b94ba00ec101806d149e00dc0148cbb17f20e5405e836b19a2295c2898471005a01fc67d89e9074e007c6eb834500360cfc31d8ded1c2a148472a81c5001e06a46cd8557018201c4015878c80db00dc0148cbb17f20e5405e836b19a2295c2898471005a01fc67d89e9074e007c6eb834514ba011400d833f0c7637b470a85211caa071400784e5117a14f422a81a91b36155c060878d0c7e00ae0568e6505f201b42d18c6b0422223c06a8174803f01fc007801b073200b401b8a590cd6276401d817b059200a452b833f143e288c48b81c514ba0b94099860910860dfc508890d01860e7c00f88bd0a7a14040a5814d0abe17ac14f8526803f28444e18a5d0406245c016802914ae07144ec800f052a21d41a984eb112a19a42cd811d0f52227c19d812506ae087c068401b805a00dc03f8a590cd6276401d817b0592270c52e82030ca200a452b833f0c7637b467d8e150a42245c72a8cbb19a2144c23881c5001e36142528d9b003631ac19a80bd06d627a407e802d006e01fc52c89d91b36361467d8029197600ec00d8c6b066a02f41b589e915ae334452b851308e21294279866b02f60b2400781c5003e297419f863b1bda38542908e55008a375c0ff802b00da2b7473287e903f2107c1e982fd03560b4c5fc866705e6033207ec2e502661a2c3048e6514222fe448681f105e603d4108811b06b20dbc5f280b70aca13341a640cd84222182015cdb1100e00aa00dc02d006e01fc52c8d9b19f632ec0148cd114ae144c2388d85094a2974101833f0c7637b470a81c5001e006c0e18701015a399406680450866375c44782f9011e2b7456b89e905b62f9426c88f70ef616cc59b40cd8052295c0168037067e01fc52c89d9001e070c0568e651b3633ec65d8cd10a2611c46c284a5038a006c3808a5d0cd605ec31d8ded1c2a39543458bf9072a02f41b589e915ae0e5c2ff80cd14161fa456e8dd681db071404080bf068e19dc0f281f7026502b60e282f5068e0b9201dca53001e070c01b8029197631b419a80bd06d6334452b851308e200b403f8cfb13d20e9c00781c5003e148472a833f14ba37b431d8d9b0aae02b46c2803b068e10cc6eb82f511e6399453f806c807700b403f8cfb006e00a465d8c6d066a02f41b589e914b2245c6cd8ad719a2295c2898471074e155c3358ac314ba18ec70a8e55067e071400782e50d1639942e58bf905e6084415088610bfe08dc01d8a0b019902b652e800f0c7637b46368a571976005431f82f51cca01b46eb407f94562962036ccfb066a02f41b589e91c2a003c0ff85ff02422c1450587e915ba168c56b82111b0a06b4179402d94ba02b452c402b9b62201403f4029805213dc52c40298c6a00a40e381c5141e260a014c0fd00da081431a89d914ba003c48b87cd021e294c1208a590cd61e5c5158a23143e169c3f9833f055618943778a0f0056079c02280310866017401481c3005a1aac3f7857d096e29c4076890d01f21da20f3c91714ba003c30482e508a614444aa8238821f245c10289d90cae169c0878a58833719ac35540fd93b20b243cb8a5880db079c52c866b040a18d44ec8a5d001e2c241cc82b3067e151c12580fd0a8e283c00783990cd6276452e8045006216240d087d700da0a0c0fa89a50336186a07ec387136a0dfc11c87d70faa0a0c0fa89a50c3603f406184950bad092e2a3857909da0e6c1b08031136908e64868ad8840b18d452e8a0f10a6151452c86f10a5e1cdc36d89ed0aea023c10281c5043e091406d42318a4a145a0f3ca2b14b1006e0b2801b0315077652b854707360274025840103ba06ca08dc4f302362184118838f03cd08de2b98dd6845f297414a842b0f8e03b2113c397074618ec2f4422584e63852108ca5719a209aa0f3c5ff03cd082e3f58049057d079e516812083c71a6411c8be483a72c2c1ac41cb8cd61f7a0acca53048204ac47f40d7842e093a051c04f073a056203bc04f017e01da02ec0c103860892023c05d01ad00665298019008d0236046822e80b3028c0498058839323a437f41b38496295a0d1c26714b906461da847280a70e64029413b8ca604ea069c0d306d1062611389ea81ef12ac0274015802600541a38192815302ac07b409d813a02a20aec2a5099e297a0acc47d02b9051616781e681f7)))) (q (q (ReplayFast.packedGroup 6 0x932014ca5d14a60af423c809708020a3a008ca59008a00a421b8345038e1224027801103a21e4a014ca5308f2025c1474017809e00dc52e82730912296416280390696294c05182410f9a070c00b81c505ba042c21984530896182403e83b1075a06040d3821701ae060c06e801c802f013c52e8a590072294c0e1834b082e0b14139848914ae00b452e8a5914ae151c4868029157a15e42ba80168053297452c87cd138224340428a570a8e105c1628021004600a456c86f10dde1f643eb8aaf1156298c09c832906da037c0678830805b18241248345004e14e4219827100f207241558759025618dc0c38a3b141e0bdc0b5401795b21f5c09c4013802e004c12083fd009a1de40c283cf0d7206f2015ccbb031e02e2014ca570a8e2b641818a0f0e6a1f5c3ea819511560b4412b401f815e294c05081f3048a23ea00ec1e1156207aa00dc8610415005621980770501003e5f280d2801337b411340038006296452e822113b2002456687968013000c1318a58800f08a41694003890e297400d8dd7067e003c4ec802d002a001c12e86090762297458a800300122964335846309e237b431d8c7f00522fe42de85d3046a295c2898cd119761ee449d83a719f6084428a8d9b0c1a0a8470a8521038a0b0417c87e91cca007416a89c6803b0bf423082e50afe0b4c3c3844f00d20f4c11486c3061e2bf40d781710f9a09042ca808f01b5006e00d884f0965006e52e80030012296433589d9002a003c45580f1003600ac00d89d90012000c52c866b115603c472a8e151bda297431d8c7f00522fe42de85d3046a295c2898cd119761ee449d83a719f6084428a8d9b0c1a0a842ff852109e213b42008283003a10ac01d89d90012000c52c866b01e22974278801d085616e4574890d002a245c34a801f036a06dc1b38123107e157c3ea897d0f96124c4b888c480771aac19c8e6502422c1450587e903b2375a015c58d0d4610ac015825d067e26d2015ce551c2a37b452e863b000631fc014800917f216f42e9823514ae144c6688cbb0f7224ec1d38cfb042214546cd860d054217fc29083391cca04845828a0b0fd2375c0ec400794ba00244ec8a590cd6000c31886ab08c613ac003803b1bda18ec63f802917f216f42e9823514ae144c6688cbb0f7224ec1d38cfb042214546cd860d0542288c70a8521122e003c6eb82c10fd20bf4169822915fa00ac45b832105ae12fc198873317ca23c42a6859706ce05bc2cd89c0805732ec0048bf9000631fc0148a1f0cda129c015403b92f627ec45d8a050b1e0b62015cc6d03a5001e004800314b219ac4ec846309e218c43558ded14ba18ec63f802917f216f42e9823514ae144c6688cbb0f7224ec1d38cfb042214546cd860d0542288c70a8521120a170c00f827504ee12a40da866d18da127c5858359055a375c3f48229000d007e482890d14ba00a452b8a591446276400a8917143e12ec55a80f90ed2144200ec905121a2964511866b13b2005448b80030052295c52e862b1516172c4bf86ab01f206640cf8769137e24441d28b8280372764004800314b219ac45580f11446245c52e801b09da1004141854313fa082445d842b0c562a2c35589110331006e4ec800914b219ac48b829d0126169a00ac42114b1002648b8a590cd600b44ec8a5d001e002416382631586169c1648853046208f2004c009002a29645158e14802b33ec19f8d9b000631fc65d835f0052334452b85130cf227a456b8235074e155c01681c514ba18ec6f68521122e296433589d9157627046eb81ff002a00b40078a590cd6276455d80bb15860b246eb8a5d07660724575823d0ff22c241ff87cd138200a452b81c50c7637b448b80030bf22f9422880a901ca03a437480db0a96086c10c845314fe257456e812f05f2166c732895701b21cca00ac21110c20b043f482f905fa399403d820b0c560664355400994b219ac01689d9001e361455d8b08800f0b4c17e4003805a005403f800f003602ec0148a5704aa296450f8a23122e113c2258453067e07144ec8a5d08422bb403183b300122a8c47c860915d61f344018509085a0a44320880f052a16b403285310006001c1428a69081e092200dca5d0c7637b401b802919762fe41ca80bd06d6334452b851308e2005403f8cfb13d20e9c52c866b1c2a245c6eb8453067e27640078d9b0aae108400e81c3003639942e582f90b46084412c82f3134231b458380f502ea2f942b28645052a136a00eca5d0c7600dc00a8dd71bda00a465d8bf9072a02f41b58cd114ae144c238807f19f627a41d3855703fe29646cd8e150a42245c229833f14a631ac328820304460bcc07a821103b21fa417e82d304520d641b78be5016e0a5426d401b805a005448b8453067e00a452b81c514ba003c11982e9086601a41e089b5010219dc2a481cf0a21005601b80291976003c00a824118d60cd405e836b19a2295c2898471005a01fc67d89e9074e006c5fc82f30422145452c866b13b2294c0bd82c9048a2bec1238a5d067e18ec6f68e15038a375c0ec82f91cca07e423082e5015a011473283d107a6051c52989c3006e2974007806101f20c4c48683b1035e0cec106817900e5006e01b80291976003c00a824118d60cd405e836b19a2295c2898471005a01fc67d89e9074e296433589d914a6) (q (ReplayFast.packedGroup 6 0x31ac32886990ad60434430820b08ce1f7c52b82e31cca395411540278636067200ec04f09120b140078009068e0d14010801714ba02ec1398aa3047a09740028027008a102c20a801c805b047c023401d852a013c1ce848907660b1405d81c90f9a296433589c101d6072c0168a57033a0aac046801c808b001400b800f00122974010848907660b1402780bb0392009c14a8273047a0e74551825d14b20924278805f086614e415589c10cd600b454f83f3039602341fb8a5701f60076120812b043a07a400e808f0c4d00b63e68a530129009e00b82c500420ecc0048345068e2964335891713b2172c1a7829904920b0c27881430b6e03fc5294021858a005c0028a59005a2434335806304e612246f68023009205940048dd71b36003c6c28cfb002e2fe42de8c7f007a011465d82e113d22b5c56e87e90042002c25285e503fe385450583e3005a2ba448682c5000a097402b8be509be297445e84e501622fe42de8dd708fe31fc1ff8065141e296452e834504ba009c31a8059134a0724552873680cb008c024816519f62fe401e82e113d22b5c56e87e91416334410888610416119c0698afd16b218441ec8619051239541fa406380c6296400b806114b9018e14a891714020d3c36440478212011a030c4eb0cd627641ff846f115603c202bc0ab0162031c52e405594ae128402c89a4808b29640048a5d04420974247800504c603241ff824d159a09e414a402d802e29740028a59005a19ac1ff804c805b002400b8a5914ba0974002802d0cd627640228cfb02ca008c02482731c2a005c010847f1b3637b40078d850012375c5fc8c7f0b7a002c25285e503fe32ec0168005007a0b844f48ad715ba1fa450583e314b219ac4ec8a5d04ba2c3c017860701e2245c26e40459072245c1ff820f01e622aa016c009002e296452e87cd04ba0ef44e0866b008a1da448b89410f5e255c4a589510d8e212a004c04f04e601d416284890c1224340228009077a11840dd400994b209cc02782c509121824486801700ea00242a3839b0046008467d800f1b0a31fc5fc85bd001612942f2803d1bda366c23f8e150092059452e8dd715b207fc3eb89a506ca00b452c866a805b004c65d802d003501361318013115613b4008811916a1011652c8a570a5e283c2a3816314ba213c089402d85c2040200dca0b07c600bc48b85cb029a2d4a009c263050d00260e282730912013c0b28023004233ec0078d85002e31fc03a8bf90b7a002c25285e51b36174c4f48ad7001239946f6847f1c2a012452c80130182011452e8dd715ba1fa450583e30e4619ac0168a0302da32ec4968e550035004e52c804d0912013c06180bf0aaa0804229801314b9013652e8dd7009a008423f8e6504e612240278ded004601240b28d9b001e361467d801700ea2fe42de8c7f0ba627a456b8add0fd2002c25285e50012385450583e30e46280c0b68cbb125a395400d404d808a19ac016404584e6013c6f68023009205946cd800f1b0a33ec00b807517f216f463f85d313d22b5c6eb8add0fd2008400584a50bca002470a8a0b07c6297423f802f94b215e42ba873f0aca2f94732872317f233ec0278e550456172c1ff89c1041611ec1db805710c1006e10885cb003608aa016c2730912013c00b8075058a29743e686c30c1224340028013125a27642e580f1052a10ac11d401394b219ac24481291422003c3e682730912013c0b28023004233ec6c2801718fe01d45fc85bd001612942f28d9b0ba627a456b80091cca29641628609121a37b423f8e150092001472a8dd70bfe2b7439187e9141608ac48b89d90b960ffc4e0820b041e03c421588610a7a27f4108839b012232ea008c9d901e1003e1398489009e37b41628d9b08fe005c63f8e15004601240028cfb14b20e6414d8b0917f216f401e801119762974170803313d2004c1c189b5018603042aa866b037628440078013091209cc14d804f07320e0c0608555037629643358a5d16120b14208829708c2153c0178a56801f399401681c50a26045472a8dd719a208440ff85a30bfe1fa43918a0b0456245c4ec85cb05a6083c23d8229099a003c57e402d809e295c3c981c70229004e00b8a59005a19ac027843302b2097452e802300420fbc16280050026104414c83070aa20464014401388fe09cc244804f1bda012467d801716122fe42de8c7f007a004465d82e113d2375c6cd802d086605641a2853904e22964335801318d6016c2d187e9006607fc70a8a0b07c639943918b0b0ca2097452e8399000a245c2e580290342009c1ac822905a63954115403b845207f41ac401382b22764009402d809e297400b8a5904e62c242448399058a0a9c06089f7005a2a7c45f84f107fe11bc14e402d802e294c0968489009e005c5298a590ca60b141cc80c113ee097452e80050051001e003822a8053164c0a9401194b229741108011054e297452c8263049900460088a5d14b209cc027822104ba123c1a2848905360b1400284330a720aac335802907fa013454f826907fe084c0be841700d500460168a5904e6013c24480110cd6071c011802107de0e64162838301861e441b38a53048a0bec13e81ed00ce23fa016ca5904e6013c584848905360e641628383136a030c060820108a6098c52e8221122e288c50f851103f6) (ReplayFast.packedGroup 6 0x18ec6eb8ded001e122402782c502ae0084003892d14ba12240ab82c514b2194c011800f038a0f1c02783c50f1a001415380250a6600342298a5d0f9a273404c81ef0802007a006c00f000a001c1e3804f078a1e3416280250a660a9c4968a5d0912055c67d8083197631fc1af8c6b066a1b6417089e90756296432986510046071429083bd1cca395431d8dd71bda0bbc19d8a11005600341cc804305720624182830b026a00fa015cd850f9a273404c81f109e629042cd825f01420a4c09f81ff13fe25e45f28699031e13543f483a10e4600bc426884f10a6385409d8a0b005500be52e842b034615344868151029e18240b98446804303dc140801517f20aa42a489b50b26016c585839b08561454010845503fe0b0470a829b109e1fa42ff8a0b1b0a0644391802a803f142446c880f003e10aa015ccd11b3608ac01582d28047001c29c8a5d14b2013c356800f000a001c1e3804f078a1e3429c8347059a00942998a5d0f9a10bc12e81c5125a2964011802f14ba001c3e683c70a72097402783c50f1a24b42448a59058e020c501832b0806294c12082cb00820184117402f83160cec529809b139a29041aa859b04be27fc0818979005b294c01482d71216022a011c66b14b1005e30c8e550a42195400b400794ba003c002848914b2013c162891700460714003841700720fcc52989cf0f9a05040e18433021605b42fd8aa7003226045798086800f296433582c5091227640078023038a29741ff87cd138200b401189171caa297452c804f0186030405d8061008a214c0238a5d10a612242a1820919f632ec63f835f009e02ec5fc85bd05c227a452c8061018228ac70a800f038a245c2908a230c76375c6f6800508a605b44ff89fb0ed2059c21980310cda39942e58a1111e6084404f81f11b3600cc08880570b4607fc5f287e90bfe0eec505872306b2001a016c02d00960154017890d0762007423185a511560a9c022402f891229743e689c1005a2964515800f038a0b14002804f02ba18240e4838100a613c4276824d055610cc01286750a66038c07380da803b33ec65d8c7f06be0b1400781c5091229743e689c1005a012c02a8bf90b7a0b844f48a591456385433589170a42395431d8dd71bda013c2768d9b006609340ff86310bfe1aac0cc842b00b209742bf818902da02645c68399073a07bc2ca8d8514a631b40478501048200742ac813d141600ba02cc42b10961154508853d02ce114c1034055891229743e689c1005a2964515866b122e0b1402783b300ea08f40ae81c900a613b42e685c9049a115431888bd11722344355405394ba1f341ff8a590cd6013c50084630b4a10ac10982a70c861a34529843308a6023c18d402d94b228ac027806109d60ecc584802d1521012e52e88530f9a245c00784890092114c3b481670b96284404f883903e224340e484ac809329744298917008f200c2578206808b29741ff800f00460714162848914b2013c013845302da059c21982ab0426294c12081c0804f27043e6891714b2288c02788030a222c0c320820712f614f40138a2304a6287c4404027849a0aac2198a1f136a0692011c91714b2288c52e8489009e0b1c50f82211406032430783ff0f9a270405383b70a2219042bc859912f60cac0bf80bb04a5007619a82730912003c09b851318fe0b1467d804f145e007463f8005091233ec5088a0f0376059c108825d08a61a24349827a803b007412e80750c122fe41d685bd161606fc2b5401d866a29743e6827318fe001467d8a59003a08442a38635068216a454484bd0fae063c4d28b0b0d322fe45f28009055602d200ecc7f14ba17e43448be510421fec47b86f4802f0fd4144400f94ae283c52c8017001e0072010c84d09f1007652b854716c6015200bc017003a294c4e28a570c6a29643358a5d001e09742a3809d0f260dec34f80210b520dec0bb8029013e0d0c4b1806e80430554455827f022610ac2e18118803b29642978a5d001e295c02781cb09e2051400b843305560164126401794b2027452b8547058a12243358a5d001e013c4da804b002e296452b8489077a013c3788429003a09cc03a401d94ba295c2a382c5009e12244da804b14b20274335800f03ba0e6c0b1840103ae076c4578197085606c40e684eb112e030c21280530705005e00b804f04e601d200bc39b080206cc132822d056a075c0ed84eb112e1eec08380c3084a1604418400f94ba2964027803914a628ac0e18017058a295c2448a59009e0f1c2aa853900120aa430489b5141e003a00bca570a8e013c52c803914a6070c51582c50912130c4e7801714b200e45298a2b082e0b1400481ab04661f6435d4017802e08cc21981bb136a28441cd81dd013a10040d980010fe61b84481816d00a5005e52b854716c618d450789d9122e288c34f81d50cba05a459a84ed0af225ec4bc85db143e05fa007c2390fae058a004c04f056201d2002c489009e0b14004825d068e0d1452e87cd004202ec1d981c9003a22f4247880f0a9a114c047814908aa009c2e68017058a00241398e150912013c6f68023009205946eb8d9b001e361467d825d003a123c65d8c7f06be001402b8be50bf20b844f48ad715ba1fa4505803303fe0f8c022866b14b1011652e8021076602ec0e487cd101e114c058847f14a6))) (q (q (ReplayFast.packedGroup 5 0x600283f10912001419982c5000e00340278a9f00ea182448689d9001e085422980150002297400883b10036029417684eb0042030c00e4021800a2a7c00382c514ba058402780750912009a00dc489000a0ccc003800d009e2a7c03a89d9001e085422980150002296445580f10092001c0068a59009e001454f807509120b144ec8333002a000445580f1001e08542298a5d02c2009a008ca5904c622ac00887030e260d9a00ac489000a057c027800714ba003c54f8a59001a01d40b081d102521de43c6821508a6090400a8081122e27040fb806101b60cac3a040118022098c3e68221050e013452084ed0bea02cc53e881d10121e22009c12f14ba004c50187cd13822902009c9170025006619a868919f6296410881e3031d004e00d80131422001400781c50032007a009c01314ba00140978a59153e294c3be8021025e003c1718408804329740068005153e09741998a5913820e7c2e587cd04be24f408189790059004e00781c514ba001409784890026045c1718a9f14a61022009c00f038a2974097848900260f141a2816d16f1004e009800d000a2a7c529825d14ba04bc1998a5903e21f3418f89cd013607cc35b8a4104be27fc016401b825e004c1e2801a803f0fc40b3401b8912003c0e28a5d02da2de200cc005153e294c52e812f0811004e244804f000a003c52e812f0f9a004c3bc80ed08a62de2009c005001e1224529833707e20852006c00514b20d2c52e400981961874028400794562962002c007078a0f1c4968a5d0012003c0e2800514b2013c01b80390f9a294c0e1824102160a0422980350102006412140098046003c0e280070a420f1c02783c50f1a0ef452e863b1bae37b42448cfb14b231fc0068a5318da09cc11280a30482064c1628009154636143048bf902b624341d885bd007a2c2c0df800b056e12944f484f303fe0ffc00f85470c6a0e6c6cd8013134a32ec1b2818f09aa1fa41f089d90cd6066c0dc801a803f29746eb8007077a00345298023078e003c24483c5009e09cc0c98d8500120b14304890d17f216f46368c7f161607140ad80a30f1a2a8c1d881bf19f6002c252803d056e27a41ff8e650a423954112863b1bda13cc0ff85ff0e462964496826109aa1fa42e58061141610ac11589fd05a6077c262801506b2152465d839b0025003652e83ff14ba001c04183c70046003c24483c5009e00341398009058a1824486892d013629643298593085627f44e687cd00ba0a0400a80ed0a92114c1cd826e801b33ec0038a5d010632ec63f835f18d60cd436c82e113d20eac52c86530ca2008c29083bd1cca39541e283c7125a) (ReplayFast.packedGroup 4 0x150c00785130026385402781270012087c05880b309ca22f428f85ab005210d42af8be519a216fc34c8d9b17f20d642d1835104521fa43478611051608fc1ec83e3002d005667d800118d60cd4003800d18fe294c328868909722964005825d000a0ccc2c9801119760b844f483ab0a42297431d8dd7002638546f6800f009e00546cd855703fe006c0058a5d000e00340008a5304ba00141998593002a02c40598029117a0b14244804f08a6190c11e89f701860304013401b85c6049c732821f0b562f9434c818f0b461fa450583e30e46001c70a8a5d0c7637b467d800118d60cd40068c7f14a6194434484b919760b844f48dd7031e168c3f48a0b001e0b8c73281c5002600140278e5504560fc4169803b02cd00560008a53000a0ccc006859314ba00242298406801300040068a5314b2002c12e80050666164c008800f038a2974009804f024e002404f8a11003d004652e8221091e0042005ca5d0c76375c003800d18fe0004635833514a61944344800b19f612e4027807517f22c2c15b89e9074e00141998a590b260b142448609121a38546f6800f1caa020c2908cbb038a063c08b85151cca07fc1f889c30a06245c16085ff02da06ec21580890fd21c8c50889fd0a7a282c115827f07360b4c09d86c48023294c15e873f0791)) (q (ReplayFast.packedGroup 1 0x122003c00b1bae297431d8ded19f600046358335000e003463f8a530ca21a2425c8a5904ba00141998593002232ec17089e90756005400c851503fe) (ReplayFast.packedGroup 0 0x296430f8003000200345298015000e114c00283330b26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008a000806000400080008000000000000010085080000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008a000806000400080008000000000000010085080000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008a000806000400080008000000000000010085080000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 79, 84, 86, 91, 100, 159, 175, 190, 205, 206, 215, 229, 231, 235, 251] 0x80008a000806000400080008000000000000010085080000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j16.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 95 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 30) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 30 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
