import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da3ac568ab)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61b435863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63b47586b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba15429815) (leaf 0xc758723e)) (leaf 0x1121bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de37c6784f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6789f)) (.fork (leaf 0x19224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb6d66234)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be35c698c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd65a5348)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de344678c7)) (.fork (leaf 0xce19431843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x10b139) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc6d8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3282d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xced96242)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e234467891)) (.fork (leaf 0xd219c32849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c460881)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b22844c889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdd5b324a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x10aa13) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x10e1f5)) (.fork (leaf 0x1ba2844e895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1a233c668cb)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61ec3584b) (leaf 0x130830))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12222408809)) (.fork (leaf 0x1101a7) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcad8e240)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4c821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbbd702de)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021c436851) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xa213c2684b)) (.fork (leaf 0x1822c4568a9) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12581a)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1a432845) (leaf 0x12a824))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be2844f81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb2d5e2ba)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa3144a855)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x106605262))) (.fork (.fork (leaf 0xca15424845) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd2d9e33a)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433829) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x5b036)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea39452865)) (.fork (leaf 0x13e2444788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc357f2fc)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b23544c859)) (.fork (leaf 0x10c177) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d88b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe05b924c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6588b)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x10714b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11620c05803)) (.fork (leaf 0x1131a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba15422815) (leaf 0x120810)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219c23827) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be35c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb8d6a236)) (leaf 0x1161b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xba15426845)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd85a9248)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be3446784f)) (.fork (leaf 0xd619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x112a23)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13a2540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21c434867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x87)) (.fork (leaf 0x10e1a1) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11e80c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1e638c698b3)) (.fork (leaf 0x17627c4e89b) (leaf 0x143856))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021842f821) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43a83d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b435865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1a228448889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x121892)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c2344678c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844f821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846e8d1)) (.fork (leaf 0x15a2444688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822c456831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdc5b124a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be33c6384f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xb4d62234)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xde19c17827)) (.fork (leaf 0x17a2c4568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd4da2246)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10413f) (leaf 0x6b056)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13e23c4580f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x11f80e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43b839) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee35c5b897)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12781e)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(filled h 42 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe17c2781f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b43584b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x11518f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc7d8830e)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19226444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb7d68236)) (leaf 0x10e1b9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124898)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c6384f)) (.fork (leaf 0xd619431843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3783f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3cc728e3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b23544a855)) (.fork (leaf 0xe21b43284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122814)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a433865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x85)) (.fork (leaf 0x1c22844e821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x13e2744d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12689c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021842f859) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1111f5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x104a07) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1de3ac678cb)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ac2582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x15222414809)) (.fork (leaf 0x1131a7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224446889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcbd9031e)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844f891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x116a2b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbcd722e2)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c428831) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b454831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422644b889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdbdb024a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6588f)) (.fork (leaf 0xda19422825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x11a804)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0x107607262))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x123896)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233448851)) (.fork (leaf 0xf21a432849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6704e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc4581300)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43b869) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2dc4f897)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0x10615f) (leaf 0x128820))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1da394668c5)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x14620c11803)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16224447889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xce18c23827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f89d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb9d6c236)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1de1bc2782f) (leaf 0x133836))) (.fork (.fork (leaf 0x101147) (leaf 0xea1942a845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1161ef)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd95ab248)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de3446784f)) (.fork (leaf 0x1ca19431845) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043c841) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea35462895)) (.fork (leaf 0xda1942682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x140850))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd1d9c244)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c234466891)) (.fork (leaf 0x1d21e434867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4f01e)) (.fork (leaf 0x16629451883) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da39471865)) (.fork (leaf 0x19a2744680d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x105177) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdfdb824c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021842c821) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1b435865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xcdd94242)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a433865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f460881)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15a2744688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d88a)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20238440861)) (.fork (leaf 0x1622b448831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1b22644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdcdb224a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de33c6384f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb5d64234)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b235c698c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x107145) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2c4568ab) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd5da4246)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x103153) (leaf 0xc658523e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da394568a5)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe25bd24e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c658c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1722dc5a8b3)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x11218f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11b806)) (leaf 0x3703e0600b91682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1bc3384f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x141852))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x124818)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c6388f)) (.fork (leaf 0xce19431823) (leaf 0x129822))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3785f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1b43584d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a452889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcf597242)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e234467851)) (.fork (leaf 0xd219c32829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x5)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc05792f0)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b859)) (.fork (leaf 0xea1942a835) (leaf 0x134838))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12681c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10c15f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x10f1f5)) (.fork (leaf 0x17a2844e88d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x102a03) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1da3ac668cb)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1111a7) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d638c658ab)) (.fork (leaf 0x16224446889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcb58f240)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023fc778df)) (.fork (leaf 0x1822844f891) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19626c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbc5712e0)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c434831) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdb5af24a)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1a432825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e27c4d81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10a16d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16a25449815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x123816)) (leaf 0x19a31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e234466851)) (.fork (leaf 0xe21a432849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x6604c)) (.fork (leaf 0x1c629c51883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2444788b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc3d802fe)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021e43b875) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62dc598a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe05b9370)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d633c6584b)) (.fork (leaf 0x10415f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x115623444))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ba354668c5)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec35863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12620c09803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120890)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee19c31847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x1822844f89d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be35c6785f)) (.fork (leaf 0x13623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb956b236)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de3446788f)) (.fork (leaf 0xd619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043c861) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb155b2b4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b43282d) (leaf 0x105603262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1541a815)) (.fork (leaf 0x1762b4558a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd159b244)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233464851)) (.fork (leaf 0xf21a433849) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x4e01c)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x15a2744680d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11e88c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23646b859)) (.fork (leaf 0x104177) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdf5b736c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021842c851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021f43685d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21b43584d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcd593242)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2444688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11d80a)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d42a835) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb212422809) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1722644a889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdc5b1360)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1de33c6388f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x112a23) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xb5563234)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3382f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x102145) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b45588d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd55a3246)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x79072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x101153) (leaf 0x11f88e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14227c4e89b)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12789e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 8 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c6588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x17e2ec5b8b3)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x11718f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc8589310)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1a433847) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14227c4e899) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb8569236)) (leaf 0x1141b9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde19c2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd7da8248)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de37c688cf)) (.fork (leaf 0xd619431823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63cc758e3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21b43282d) (leaf 0x131832))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba1540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2644a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x122894)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21a433849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc157b2f4)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f63cc698b3)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdedb624c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021842f851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1141f5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43d83d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x19222424809)) (.fork (leaf 0x1161a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d638c5586b)) (.fork (leaf 0x16228448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x121812)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1a233c66851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023846e8d9)) (.fork (leaf 0x13a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbd5732e4)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822c456891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c4688b1)) (.fork (leaf 0x1722644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdbdb035e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ca19422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e27c4b81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1c237c6789f)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb4561234)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21bc3582f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xd45a1246)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21a432829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x6a054)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc4d82302)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43b859) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be35c4f897)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba372)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0x10815f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x17a2844e895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1be35c678c7)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x18620c21803)) (.fork (leaf 0x10d1a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a224447889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xca58d240)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1a233c668c9)) (.fork (leaf 0xee19c23827) (leaf 0x12c828))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4e821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15623c45883) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba56d236)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x108a0f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x107147) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd9dac248)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a233c4784f)) (.fork (leaf 0xea1b434865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17e2844f88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ea35462855)) (.fork (leaf 0x1da1b43284d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xd259d338)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c234466851)) (.fork (leaf 0x1d21a433849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x5702e)) (.fork (leaf 0x1c629451883) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc357f23c)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235464859)) (.fork (leaf 0x106a0b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762dc59893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdfdb836e)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c658c7)) (.fork (leaf 0xd619c32863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235462855)) (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13625449883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xce595242)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c234467851)) (.fork (leaf 0xf21a433865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbf57723a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd219c32863)) (.fork (leaf 0x1e22c456831) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1722844c889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdcdb2362)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e31c4784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc758db)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb6565234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x109145) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd5da4346)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac3182b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc6d8623e)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x17a2ec568ab)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe2dbe24e)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 6 4 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188a219c56913721b12218c2eb05ce0a3a217c43b088602cc230829283f3231c0fc88cc885b29c4511871a88570a6c33d86ad0ce910a60df8a6e884f28dc50189c114a110965048a0d0719107653d89f3164227ba20dca6b014e094c071441990aa213c14a44178c4e29aa20ac92d12762a1a207c8d7081d104e4878907150d103e46d8294881b18ac535440b82160434149440994e2288c53c440586ea0dcc14743ff813a037a183c2ef060d0fce1a7835505250fbe7718ef286030c046a243e78602350a1f0c3011a810f761808d3e857f0afc62d43d3857e31621d8c2bf18ad0eb615f8c5487130afc62942d585aa31321c1c2d518950e0616a8c4886fb0b54623437b85aa311216dc2db185d0de616d8c2c86e30b6c615436f85b630a21b6c2db184d0dae0058c1e85bf0b7c5e6436985be2f2a1adc2df17910d6616f8bc685a30b445d642d785ae2e7219fc2d717350b6616c8b8e859b0b645c642c196fe0b041668b7086470b045b6431f94d21f2a18bca690d190c26534857e809f298c027430787ae0f12180cd39000234ea17cc7290e561cb4397829510da21c454342f5837629ba179c96712d20a4201cca73065200e419842e38d962ba436442e1974a2e9c05542db98460a6c61242d59882310c0abc15714dd0b4e6188ab518650b3e62e8c5f0597062453742bf989e0a8c62842bd981e30345f18aaf17c9002e5e8800b05ba0b7c60482bd177a2f345ee800b05be0b4460482bd18162fc45f98be317ca2f645e582e117750af65fd8bb3155a2ed2005c2e305e60b7c5e782dd17820b6c5d882d717460b5415f82cb059e0b4c15e800b1de23bbc599400b80162d0215ec2bd169d0b4e1698b58859f0b3c5b342cb85962dda15fc2bf170d0b5616a8b9485e72f445f042e385be0b741688bf517ee2f8c5f28bd117ba2f345df82e1975a2e945548ba685830b045ad829716b90b061608b5e85bf2f0c14e8bc485bb0b4416d8bae85a30b7416f82d1059a0b045c08b8316f62dbc5b88b6b16be04ec5ae42df85b22e4216ec2d7173d0b6e16d82d905aa2e4a16dc2d717410b665c4800317150b5e5cb829917310b5615f82d117090afe16582bf16e90b2e16782cb16c90b3e16982cf16ad0b4e16982d51dde3bb459842d580162cfa169c2bd16990b4615f82cd16e50afe16582bf16c50b2e16782cb16a90b3e16782d11dda3bac59742d180162cf2167c2bd16950b3615f82c116c10afe16582bf16a50b2e16582cd1dd63ba459642cd80162cea165c2bd16910b0615f8b5105820b2c7738ee516510b2e0058b3685830af45a242bf857e0b047748ee716550b060058b38857f2d1c15eca671685002e5318b3480130024573800a85770024572800a85730024571800a856b0024570800a854b002456e800a800f0024563800a800b001454b80068547001454a8006853b00145498006800700145488006800300045478002853700045468002853300045458002852f00045448002852b29a45328a828527299c5318a80852329945348a7e851f298c5338a7c851b002c52d800885172954005428794a6002a142ca4f00150a0e526800a850328c4005427f945e002a13ec9d5001509e64e9800a84ef2744005426f939e002a133c9590015095e4ab800a849f1f9400342478fc6001a117c7e1000d08763ef800684271f7400341f98fb2001a0fbc7d7000d07d63ea800683e71e9400141f18f32002a0f6c795001507ae352800683d31a8400341d98d3e001a0eac69d000d06e634d800683531a6400341a78ce2000a0c9c66d0005063e3358002831b178c003417f8bbe001a0bbc5dd000d05ae2ed800682d3176400341678b46000a0b2c59b000d058e2cb800682c31654003415f8b26001a0aec591000d056e2c7800682b3163400341458b16001a0a0c589000d04fe2a78002827b152c001413b8a92000a09cc0070a8e001209bc0070a8a001209ac0070a860012099c0030a720002098c0030a6a0002097c0030a660002096c0030a620002093c0030a5e000208fc0090a56002a07ec51f001103ee28b800881ef13f400440f589f20022079c4f7001103c6268800881df107400440ed882a0022075c2e300090396170800481bb0b7c00240d785ba001206ac2db0009034e16c800481a30b5c00240cf85aa0012066c2d30009032e168800481930a7400040c785360002062c2950001030e149800081830a3400040bf850e002205ec285001102ee1408008817305ac00240b782d2001205ac167000902ce0b28004815f058c00240ad82c20012054c15f0009024e0ae80048123056c002408f82b20012046c1410001022e09d8000810f0354002408581a60012041c0d100090206067800480ff0334002407d8196001203dc0c9000901e6063800480ef0314002407581260002039c0910001015e047800080ab0234000405381160002028c087000900f604280048077020c00240398102001201bc07f000900ce03e8004806301ec002402f80f20012016c077000900ae0198000805300bc000402780560002012c0290001008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x143f4451d85761472071c0e314d5188e3118a6a8c43188453546638c4a29aa32ec8cf14f1196e4648a788cb3234453c431782ae0c5a32bc001053d1676001859c8cab206c5394653903229ca328c2990129039e0738a6a81bf037c53540e181c229aa194c32914e500d614b8034838307045374327864e29ca172c00505c9192e151816c837b06f4537408980060222144c29b0ce9001e00382888c930cc4539432f865e29ca195c32b14e519164088a728c87204c53946418576294231fc81714e518f64668a788c77231c53c462f93de29ea316c9f314f518ae0048a568b4b27ac53d456f93ea29ea235c9f114f5119e4f68a7a86e30a642d2435b88ce11ac542404d809a15bc53942d986e20d6c60b8c0f181a18ac1ad8c17057a30346078c190c9e2fec5ff8be917a20b62315ca6b02250d6e1ad862b0c5a0d6c5e882d917d62f4c1ac859905c20cfc16685bb06462da454e8b6a8c5b0d6c5f28be917a20b62315cbe317d22f4416c46299bfe14b4700462787ca24341e3461d807a0a4a30cc9a71626267a2ddc5bb16f913ae2758eb68c2f13ac75a435b86b63012170c2e1175116662cc8bb68c2b2054539461383c61652105c207156e082a1abcdad06ae36ba2cac29906ea1652308cce30e623392307cdff11ba3802304cce30e6e3392303c40507b60f2a302c0050525178e68f82731a3917866d688571b5d177e38d8a70865b29cc1988a9b06591776159838c8bb726cc2c4458f8832163c14a41c3838629ba2ecc27314de131c03782f48baf055453745d5940627f454345b38b6616b453583db01bd174e50682b3087505fe53d817f150e27f44f845d185d20ff42bd45c38566138c21d45c191b2235454345bf855e118421f45bd94d6039c54d80e2885b29c42e7842c8aab1ff41b5c56110250b7635686b305210b6e12c824085ab1ad435b829085a70a5c2aa42d188be123a046c08d018e0a3a15fcdad06ce36ba005c2d30b7a0afc16a82d7187e0b6c0058bd105a22f641b582bd17d9002e1b582bd05ba2fc4603800b184116f61678c6885a731ec63c85bd05a631aa2dec2d718760e0c1e98379859e319a16bc3790b7a0d6c60382d705ba2fca2decc1d06b6300c5fd8c1b181e2ac4606435b85ae2fbc5e882d985822f5216bc2c105a22f6a160c35b0b7a16fc16b82d90b760b022dfc2e1175516f62cc8bb88b772de40388b7a8b7334ac0038d2c8b6335940028d668b5735cc17f8d74880738bc2018e308b533a242578e8a86d33b4c15d8ed485bf3b6c0048edc85bb0b445ef82df0b320b745de42d186d216a417082d08b5316645dd45a79ab20b246ab45a3883e10ba2d0c1530392070a2cfca6f039a0184214459b94f6126c23e89ea8b332ecc2388bb48b2f303460786610cbe0a522cac09f0129164e53987fb122e157c40941bf94f627cc4fa8893093506ee53781bb012206fa2c8ca73122e29cc2b487f51025163e3db881a8b170004176858a8b1b270c4d789a48b170aa414f4589934e2c544d045878bce15742aa458392aa1f422c0c5e50bce0a42234ce6f08d239c22bfca7b13d62c6c4f9457b87e60a4c03184788af3257c4b082908aeb192414a455b87fa0f1a2abca73066200e4221843b01ca02cc1494553819a0a4a2a8c62914d5153e2058293008e03a22a6c80310120a42038c07114dd152e210843d0a93118423182928a8f0d1c1a58aa08a8b21ac43a82948a87029c06f44af895e26ec53945418296123a29fc92f127e2a1a29ec1070a770a54002840a8a73226c6ea45378cc6199454345358db61b5c54345338db21b7c543453194de13f426084f3068206ec0668091052511f644a847c8a5f17ac482452d91da239c14a452b8fee259c4d045298f66149e271838c8a4b1cf45434523919629e2290c4191029147e64b8cac8a371edc14a451991a22bdc465418f831e29c2261c8d115f2233a0bfca1b098505ae535817f02d6188225bca6f038a2ae421441a7834e12da28bc26b020d145653881a903d21c8a289c67d0ce90ad674e82b51d3d143e1e38adb078514266e88de48a0738ec1528e3c849f3af412744ff84d6040227cc4f914e513f6260834489a7134c763424f89a63b12117ca73045e093c40844fb84862b1411f448d8ed6123227cc83510562052246c6b103b31b1c0ec86c482ef05dc24641e983d607a4361448d891a0a5227bc5e50b491236539848d048e204227ac391159a0e4a246c177091913ce53784c1085113be4d28b27134513b673784651ce113ae75884e51d65136653988131622204226ac8e9150d134e76082b91d8506e644782f2835306a40dc86c289a329bc0e28ab90851133e4dc87ef0d62268a25ac88f0969132e51d8a5689872884543449b8dea1bcc1484193893629aa012c037004e0094537826b0985063e0c9818f0e49130e53784291572071225dc465091d12e653c8939119d12de0c786c4896b223414841c5838a29ba252c85110a62a1a251c2950f6e204224dc62315f61882248ca19143e2a1a247c43f159a1102246c21d0529122e53c88cf163e2322222ca6b0ed6111223fc8950dea17bc2d2447d91260a4223dc7ef134511e61a48acf068911d63788a7a88e70ae427f447194e2174c53c446f84d60922219c76b0d6210ca229c2b9074a13fa223c7af1025111653589170bea)) (q (ReplayFast.packedGroup 6 0x7dc29143ed92560fb453947f5874e0a4a3d9c7b30ca91fce1ae8292893312645424009943e00223f4ca791446173c31d47d1814e1f423f3cc9103ba324a3f2cce30e763392254c4a905c3137428e42c19be6381a15ec2c1057a0b823f1c04d0ad2037a3f0c2f105da1efa3efcdb70fbb362c6d047db99221b5464947d981c600cc06f451999220744649418d94f2063453844598a3229e222ac455159e11623ebc67f0daa1b2a2e2c8db0b8a18f23eac73f05291f4e65c8cc08fa3053c10147cf90aa1e3a121c26b048519de16e86768f93259c3e447cd99c61cfc67241d58cd607542ef4009938a00223e5c9b913411f263d786668f87132453747c185fa0bdc14747bf83c2078c14747bb84b205c412147b99a8e0adc6a447a58f4a29e23dace2307e238920c6c5c70c7a0634335479988be1e6233bc67705111cbe2358b270c5d1ca6394872e8f672bb432947ad8f8a234a3d5c26b01fd1cbe3978a868f5337dc70547a784d6061c11f471f80da1c7a3d2c7a5081e18f23d2ca7915f2171c3af47a387b60f120afc6c502be1b2a3d0c2dd13411e7e1d082928f3b3a4c2648e948f370d6c149479988ba2a123cbc72d05291e561368a848f270f2456a83c48f23330466b478f94e6159c3bb478b937218523bbc9b90ee31854585863e8edf1cb42e3866a8ebf29e420782950f8a19623aec5ad06e11d6e1ed83c88eaf08fc55e824482cb159c30a81650d8d058632181610ca91d365398569137e190a39cc5cb06e118ae135810284fb2714315427784ee09f44d144a588321ce4252455f8abe0b4a3a5c6af0d560a423a4c56105a51d162118421051d150e01f85428e7b25ac53d432b86562b2c197473794d616dc32384168e671ec433347278ece1c9635887608b1f163c53944e589ca11aa2a1ca6b04be150a391c14f095a0acc2e18adf08711c8615386568e3f00fc0b980348e3b1e1c538471b8556195a0e4c1c9039a0a4a389c0a707191c4653982b3095a0ca237ec6b10def26e42c445dd89ca10141eb85dc8bb71ac42ed46ed94f628144ae84668db70c0c182828e8daf2bac535804d084e037c05344a5894a1ccc20c46d392c61f1c333442787da246453942bb922a0aec3bb84268da329ac0738aa701c11b0e05180e28d7f37646fa46b99bb237ba354cdb31b911a9e6c38d9c86fb361c6d1433f867e0df234acce919f916c66748d0287130e2466945a9997a334a2d3ccbd19b10dee1bd8cac859f0b3c644459998de32222c2c2cf190515ae6378c828aa7154c2d48cea8aa70e242d38cd487130e242cc8cbe87130dec2b58cae86f70dec1c48c9886f70b3c1bd8c84859f0db41678c7089ef223c2d682990dd6172c27b44eb92aa1612208c9cb0d290fbe5148a1484f7292c3e7422184f6088202cc41100b10b0616085b085c30b045ff82e10aa630521b6c2c106da0fbc60042b5856a13aa352ce6b1cf51a8e7368e788d4339ac73c469f9ca2398234ece511cbd1a6e70f83e08d3337ec70846979bfa383a349cdfb1c1d1a466e88de68d1f36a46df468d9b5636fa344cdab1b811a1e1d88d928603342418046859a160c0230bccdf19e9178e6708cf68b7732d4664400b801632922dcc00b194516c65ff836c858316c41608bd68b632f4c5f542df9d960b7a1e9cec905bd0e0e7658ece86f33b2476742d785ae3232191c2d71915002e16b800b191d0b661918c7285af16c41bc83d307060b6416b8c3c8b630c8c63b45ab864631d216fcecd05bd134e75f84d289d73ab427545039d52185a15ace8505690f9e74083e687c338b41f043dd9c560f72201ce290a06100c71a45038a0639021d8cd5507610eb66a983ac870335441c0437d9a9a0df2180cd1b06010dbe68c836e86b3345c1ac433f9a260cfa2d4ccd10b4f32ec2ccccab0ad732541c4cc8106f70b3c636436d98260b82167c553059e0e241bd8c3518220db2167c2cf18c1154e5fe83ef97a62f9a166cb6b05990da65b482cc85bf0fbc16f83691db10b7e16f8ee087df0fbc2a983691dad154e16f8ede856b0ad474d85a91d210ad615a8ea487cf0f9c74c85a91d1d0f9e15a8ea287c30f842018e3887c3140c72243dd87ba100c71b43dd8a06390a1d8c3b107ba169c6b143dd8b6235c21d8c5ab1afd0eb61d683b10b4e35821d8c5b11add0eb62d58d7c87030e041d685a71abd0eb62d88d6c870316ac6bd437d86fa0e042d38d5c870316c46b5437d8b5635e2180c30106fa178c694437d8b7234da1b7c3e706de178c693436f8b7234d21acc3e106b2178c69243598b7234ca19fc3dd067e178c691433f8b7234c2191c32307620b6461c838086470b3c63242e185c20eb41be836f186d0b861678c62859b0d642cc82e1067e0b3419185ba866315ac0268a6a853f000453983310072154c14f453d8b9e11c42e3853c8b0f0b742a682910aee161a340c7f90ffe0ff41e140958532026c04a447b937211ea33cca07141a0acc22141438536108c0a381428ba7281c2e94675852e161a289c29b0a25150623185408ce700041548421053d132e14d818102aa050a004c009099519c614c84f68cdf288c538447f853211fa312ca6b0c4a2bcc206416d84822afc122414b8546118c0a981c9029605b20fcc1f914f119b638f8a708cd71c8453846698e3a29c2333c0010f550ae615c8a328ccb) (q (ReplayFast.packedGroup 6 0x11a42364009928e002223fc77114e50fa61f484a886570cac53943878db2324a1c2c5530b310dfe2d785cd08fd088e3618a6a840f1cbc53d408b86fe021403d838514f2022c2038989040e08c4081893d07960bdc17e87be840f26240458a79070a0e1c040808700f602141bf84070ca2263c1038223020624f41e589850f81263e38d8a709313022c53c838500f602141bf8988931b17cc2f782f29097212c538498b901e203414849898f2624f4203862b14dd261e4dc880a930b05241024983880e24e41e44981944611aa4bfca0514f5130e2618a7892f7386c1ee408b811629c24bcc185074f01b401a416784aa0934542408b82ce29e41d3808b10ee203c4068a7b144625b424d85cd12ed022e1bf808500f6021c04083a7070e0e140b3808b14f229ec4b685cf12f1022e53c81e514f621ec511896d0b9a25dc17f808b078925de53d8b17101e196617985a482cf0e141c383a70102021c03d808506fe059c538897b0116196238dc97714f519660f28a79158a29ec071887b104622ac45783c50fc2089e53989b90ad2190a045c1e514f21444113823114f625dc100887b144625b404585a50cb217342e786130e7a0bcc1648103052e0edc38d828e92f729c41bf808500f6021c04083a7070e0e140b38a7912f20e9c5388a790b9e25b453d497980f602141fe87930206088c53d895512ef21ec50489758dca208a4b6ca7910f6288c31e496b90160a521e6c3fb0a160f324b2c87b14f521c63978a7a82cf21c45388a7b14f221dc511863d02ce173c4b581e50dca1944102841b0be6126c00083fd02922594147496b94f6288c51f857f05e617cc20d496580d604124b1c43d0886054425786c490e3258c486891110e229ca4b1ca7910ee241451f8a7a92c301a428b495f87fa0f3a266ca6f00de133421481df03b62a124adc103153e04122d5c5ab0d3916f653580a10b79230670384039182385c2014959992214cc64949579922077c64944ff80de13fa4aac081010e081a03ec07d0106081a4a9ca6b082e2ba42a8494f8f0e1d824a5c40700d224f427f49459bfe0e9c7004117981e303408b43659b5a2b646d7436186c20d94542493f92821b8e48889048227044c32f8a6a8b5b1b8c2e6875c82f317bc2d686e3123504ae0bc817b051d04963cc81250256152249dc5690efa1b1249bc0dd052501fe101807f041124be5388ccd0c22335c676485d8ad22172495c4e3014e08323ceca6b17ca1e722d0c5a114dd249e0228925839a06aa490ca2314e12476443888b0521246e44589198b9a0dc23a0c5d70bb118266718ce50c121d0454347ff854e0b9c3ff432980820ca21adc10f02220d6c2054499893a126248accf3199a335a478c55d05a51f963f287cd052911b62368a8488e723c42394445815611140534913917e396a487cac90721242e3018601052123d615888f4920311c431d48f9884e24341c848f5872a2a9c1c745318f0e177a279ca6f0a6229bc03284c1068a014427948f191ba29e2477c1490405238e53982b30aad234653781c1153e070a298c06f0a61233e4dc89aa919b109c486838c888b29ac2b48444919702941c84077820201dc07f48c987b60ddc3c941618caa05841238294918f17e439c45758c8e15d2462c2b3084902be10180af040d230e53982ad0c91211e087811115091ed6041807d04011e761b6882e8f3710143d1409188a2116c048879a8d37247c4948a868b571ed434d44038f6a100a2a9c79d0b550cfe3dc833e87031ee41c042cd8f3a0b342a98d02875b1ee41d646878f721a1a191c79d06450b663ce82d8859f0b343ce82ce85af1e7416b43898f3a0b341c44585859a1e742c245bb859a1e742a98cfc86db1e74166836c857b1e7416682bc86d3002c2dd42b586d20ad21f3c36907cd1a7e423869e8d3b211c34e43dd8f6a0f721f0c7b51c420f82460c8471c9922fe4238e4e917b17b42f88290917724a432048b98bda17c417948b785261524158843c916b06040c2828e91670a4c2a482af0879229e25f815505e921fe06a829290f329ac1ef804101bd21d65398041065521ce671821b19c921c653582530b7921be2888a4102d921b617682f1051d21ae05384e30715219653d86f114461692431c5c70a452186129816c90bf0f6c27a464f981e193c606485d8eea1b121bdc2cd0f3a31fc1bd485b86a20d4c5424859927224122e2c3f3058a0d2a2b8c5c514f115662b8855905a51f4627187d090ab0d5c6d0884d9b02362a36cc6d91921212e3348b030bbd1fc63f587f105211e864dc87a0907f13ec288857e8b7326c44d4400b8f3a16e44258c7d109220fc005484b8646002a424c51918d5211e723873d1c911e76618815118650da63ce8a6e859b0b3419883688f6b389471187b5108b0fb4535483f85b20b5a3ddc5f90b920dc225ec26b0f75084e53985610aaa084c30a417d82fa12f424b48378832151423c405f80be009401a44c9899212fc4d1406783ba019c25b4835830e06244d0454394d6150c3df4831899212fc4d4482f981e044c60645fd8bf217f4148476f8ede29c2413ca7b1112208e53d8a230e5d0176012805d0069207e25f8496903717243384819830e205e13584fa902b12bc16e84ee902715a44dc82dd03b1204615587fe9017185410986428fff0b1c32b41f7848e) (ReplayFast.packedGroup 6 0x204621088108ee31dc453746d991061b622bec07114d215f2184c07106112abe4868858955b0b5432789a28a6329c42e785308fbf382c6f48df68b77102c080404385e2010a19fc0b10fbd05ce2dd833e808705cc02145b199da16c21accde91be50b3616683589557194c5898644955317bc2f98290954f0f6c20287928b4f147c2d34aa585d2156a550ca35140215ba297ca3f0ff224f42974a2b922217ac51543dd87e60cba160c2c107b9295e6dc8a56953f18044c549b587ae0f2a3bcca35136a1de445d4a9d981e047460645b98ff228fc4ae85b88887110c559843c953709ac1254a9985461d7a54bc12b0481188e1d88e6682bb05743114a958f7e092a4a0c9410bfa2612094c12902492a4e4b3849b10360bca548cd0506dd15e616a8579134d2a3e0288936951b326c529498994f625744c44a8b9b6e295a2c7c9230b1d2a2628f8cc2943b147c2d446a9943a1aa2541cdb714ae3772540cdad06ba36ba41fc24903ca20fa53fca59000a1f92521ccc3148529f60028596948733344978cd7148529de68083588fbf025c32845f78fbe295a2c7c4190b1d0b4e2fb82910aee0b4a53ac041006929b61ab8d8094cf0f8c28e4a6580ee0a4a531c2f30afd29864fd887094bf161c14848cf8fde233a392c6f10e49161e14b8586937b15a44dc81d88ae329e44a4857091c70f5c471486394f2236c43146ef8dde26f220bc6930b5505760ae84168fbf36645398d8306ae1f7a4dec5cd1379297643b87a494b70fb448883c6949b21dc526481b8b5e206a52ccce3042e3392515c98b145324f4482458f88fe15942c74a21853a0a5249fc14f1441140e51f8805127d016e1318624804b009402d424f8a06093a510c4e7140a10ea1bdca2117a20dea354ca290d510b365e88a2105991a4651486908a1328a428442cf97a20b3a1c4cbd114420e222c2cbd10b0916ee5e88a210b750af65e882bc8a3f288428f436994420da2005ca21001632d466544d39456134a127ca2b049d295e5148dcc94ab28846594a53944232c2528ca291b9d29364028a4c8b3b19842b2859c80b7016c01a4a4f87fa0f0a3cbc72b0f2d010e02189ec949b244452385f510b1292e52385f50ec1292639e881e948733bc65c85a8946f26cc35889a0864f12bc19345b18b620d6237cc6f912d21cda519c14913bd28c64d8895d134100ee3c386e10e4d00b6016803b096d28be042803d126d28b653984ad064d0d961b28d9894573ae43be8eba9453370c1bb8dc4863f152403b83f708021e620f9c2c903e60c7a206c41715d61032513c3fd0a1d085e10d82170525288665381e51951287e2218ab7087d201e4898e6690032004403829086530fac1944a1d8d4e1a5634a833e94330acc21c4a1787962b5c1e44a1587fa0f1a508c3fd0795283e53c8523163a196a48ec291123a199a3cec89111120f5c1e5436d97a20db43ce4a0d914e3692505c3db0791193e3fb87fd05210fd61f9821110b50db61b682bd0c9e2fea1eac3f507aa0f1a504c2af0b7e2adc22149ff85260ac421749f986b233b468049f5816a0a4a4f7c9ef0b49272e0a3843a81030e34040839486b3272c1ac433f93960cfa1b7c9cb06dd1a164e586848603272c18049f389c6053c21c8adf087527c651186e50b4927be582856e927f17ac49f49ed80d200d2368ca6b008a1b424f5ca6b124615a431149e980de1eaa4f3c14f04a21efc04f820293cb29ec52288890b4917a62f487690ec1278e0a68463088124563078dea8fa733c448a86110fa5277e271820293bb324436e8c9291af29e43e288d709851d7e6d68daf057e1fca366c6cd15da1b2a2b8c5710ebd1db63b2876d150d276e002829493b3028407449d78166110a4eac2630d8d1bae1a58aa1068d1ba637486eb0521274e6d685451b5d2746263806f0681273e2f982f28b7b29ac08585bc8e6f29ec44885a48aa329ac2a88ae90e6d272e68782631a190b5e16b8c7f190d157e2f8855e938f143428740bb840602ec10248f9856210e236bca730c7e1b5c32a471d84e61c7427d4393879e0f8c1ea8a84819f032c067839281af03ac06b83928caf243421388f901aa0e321ffca6b07fe0a3a161c2c30cad17de2fb85fb0521270603783fd0681073e0e781cb150926f62d78370937729e431d8b190cb5267e4d48b01133d26de2868187049526b6016803b037926ae1fe87c10a1d269612887bf04812676139866a8e4b29043c385e90e49135647084d49123224453c4675825e19d24cdc253048126660a684388aa31544535496b82d225aa2a8c5b70c8e15424cbc881131119d616e867493230e4c5558394931f2034407849a931328143dc45e38bc6333466d4985921a220448248bf901e26820b4c66302d2188a3dcca7b08ce2c242b7469f8bee17ec179469d8292132a1f0c3e10d3d0e061f0869c86b30d641c043238646327a16bc2d719411a7e45f869e876322fc72e43ad875a1ee41d88d94918f0eb46c848a7875a363a1eece1d07b91df653c8a2714e1098e131877d14d5222e12987bf0489205624f88148bbb28242ee481185ee0dcc408471389c61c4a3e4ca2314e11dc60c188a68e5f108440846d98fee1f22369c49f095e1ac42c445298f5e14a2361c88d0da515562aa8a728b3329ac1ed841a8953139c507446d9116231a234ce6f1ce2)))) (q (q (ReplayFast.packedGroup 6 0x29e449c84c2820f240408346eb85260fcc16286ea926305a420c486794de0724149815311a1128e25182928aaf02042ab438395a20d0a17cc38310ce0be2487c28f086221a645a83a690af243c1c747d3998229c466e87d2908b0bfc3fc850e9073101c49e83c88fcf0acc1cb478f851e01ac03b473580e60f0a37ccc910a0e06bc03b46ed8ad226fc367463787b6257a313c3fd13d1168e238863c8b0b10041fb81ce8a5f2fec41785848a3f1cd4252413d94d616dc09e43e587ca211228dca79127a2b5a283cc91192629bc3f38a488a0311c431b80fe8947023c05688d0893b1bc42d24497922e2224297449380de09ac1fe81008907078c430445d83ca21820eec1dd0d8d0b8625582e088b714142858a8487c715243cc806104d2046408043d585f6289a166c36d0aa6321c546856b0a3e290c65c8ccd059905f6250817c8727006400d801d0ba102de17d80b687071ca443482f886b7042c20581838fe6058e162834282c31524162845a827b29ac49185690c41043e0a68463087902de3588161021e29ac3b580b713d615a42db813d0c490586539849f0982107c56e413d924615a43b583fd00de130420f8add095e127c25081d90d8e20dc0b184a2821f04f4037878f14f609ac1fe8101021a01dc08780ff08e2060c53c887b02c2107c18f8a711302138c50285a3087a053414982c5093e29cc53c8a7b10f61e3c4c083fd09822c0c2418627072509d63f68aae84c324c42994183893a14041308382827b2c141fe89c6816f107c05b40a9829a02a421c41058ad21b1a05bca2914f629c4378878f07aa29ec53886f107fa1e3c0b084c115da1bb40c1835b14e22bb41fe84af093e120c539862707c6265453981610f1e29c453d86f10dda060c1fe806f098229e44c084e708ba11c42e680ff020a0bcc13a813d016e11fc162885688bb29c453c8a230de20ff4037839305920b14431851b150207521f1caed0f1e219453c435b892e287c280850708c60d6c27f43d594d622e42bf8a2314f10e4e53c8a2314e6270442b87b3113a148c41c896c83070ff40378a7b0926121c50f845d08c2118c22f840b0202256c1348275072601cc53c81831446000437c890b07aa28541f1879895db2bb453d4a298eb229ec3c78a710d3e15fc5118a788fe70d9c3f949d790ee28a224cc0a9087a02b404781c688ef275c21d40b7821e0444205814d087610f423b8498815302dc05481c68faf1f5c2144b0d868a03341a04b0b859220e41a04aff84e62bfa2ffc5ff00752c2653d87c90add2c1e2848692950309cc579420f869e0d541074795858a0d3c1a645478fb6277414a426584ca1e52107c219041d0f4e164854682cb059453942bf95160f4c54082bf14b21a52580c899113a1eca3c7ca4114f5164e46c85928a3729cc41b86550f1e146a57cc2c50525058617d81608a8b29cc0ec854495e3248c2b484d8930329ec37889808cbb11c432e4add830e143424b4a4983ae0a4a3fdc0650689164e46a840f0ace2be21b5ca730ff60daa059c0b3040105862868b0114f629e45388a230de227940b08acb030e29220b0ca7914f629c451186f11602279443d82b714e626e42c984c114f229ec5388a23160229cc4dc890d160a01bc43d82b707fa2b7443181608b2729ac2f6859305e5058603782b714e6243456e826b01fe2bc423882a3141e26ec47b8160960b29e453d8a7114461bc443d8a4508d617fc49e85cf12da22645818904960314345804b0394f629044ca886496030ff4287418b8592115a0c1c18b03051ece3d98a7295ff055c17a4219843208541494afd82a6115a57dc153038d2be629a86c68cd319a43368b0714e1039e05080e695ef075c0a981bc95bb0b2456e834095eb05341494af3837616ea578c5bb0197032c069834c95df032c069834288ab054c23184548307060c147485780de0ff44e0885706992bb643d8a7895d3290453d4ae799da0dba10bc73b13b6085a572c58f17c92b862e7866a8acb159433149b78f7e26da1c4cdbb0d2105ce0b9838915c12b8e2f08d8295c3184434a4add94e61fb4412865495b700143cb4ad98ebe0a744e9458f94e61fbc2c74ad78b9e18f255bc405156d2b4e203896c94cf1a5426fc7e5000629621c1c4df14cd0b7e1c182de959f1fe452389a2959b1704564c63d161e148a54cc8c71b491bbe54c89d283d707ac14a45458a8a19121e9cd991b1a1bbc6d08d8106ae2a2a1bcc37907a51aa628f85a90d5124be4978a76958f2c3c4314ac585d2257a560c25902e22a6a55ec2bd0ad52ae66dd8a548d7337a435c4ab787ae0f122f4c6e10bd12ad66c086ee804b00941474ab38f8e1b62512cdf91c151bbe1be8a8b14ae17846cc86a682e732e4666817287eb289413e420f87ea083c42d45ed8bda1bba528c8dd072d279e03583f308f11c9600a800d13cd1a763b587248d0b108c0f0869c875b1a141d6430186020eb2343c6850d0d134e18086868707134c1c1437989a60de2348ca510d212ac65288de294ab29446f043238646295216bc2d714a90dbe683836e94a7327452949418fda25024b1c44312c5163e2c78a7295432a8453d45039102140a513c5f5144d1be637c8a7a86530ca45394a699272101c03783448ceb049c33a4997932e29ea441c41f02ea128440f477f84c61dfa206c40d14d5) (q (ReplayFast.packedGroup 6 0x206e4f78a7a8a3f221440d412f8e7a2b1a093c12f024d04c6098851e90b31fb442c4b73880a0e325b8ca410d3e224a2d6c88f0b590c062f18300952f2fec33a8be486032a5c1804b6f93722db651f87f913411c3e38786c48b7f1cf44ae85be8aef20242bb4b6b80820614178c2f113d92da615e855296cf101436845db948225742ed45778aee19d25b2c2f30a2216222ffca71199a184459c432d948e17fa157c2af06592d8e25a886496c3102c0744b5f864632e40058cc50bc52d7643d8a78869b1f0c1a6414382aa050a244c7c3091213ba1f8ca6b07e2038a5adc09905252abe2b4896288ef29bc1398157155d0c561f9831508ed041e0808407020d1f2e3e58a72865329cc159832895570bfc5084605955629ca08bc117153a18142cb48cd94e618fc30a82b7119924f62e7893d0c751d8e3708763166505a6535856902d11e2e539864f0f152d660f2882314e12d5e05389de94af224453d46a79516295c1b286a692bf0f7c4af4b558696277453f46d187d61b42153c3eb054d2406480862696a729ec44789c690371bd440d4b51813a217a293c09f0a4d194e1c8838f07ca0adc32941cf873e0e640e74b4f9446126c2d24921924215fa39dc73b14e12d365398923130d2a0654082f496973664292868f14da229a5a4c171102d161e4b382f312d2161a04ac7bf01292b865118ae0936f09ac4db4b2f87be0ba450a4a6182e211ba50dca1b14c12766286881889fb0ff4597412982162762066c12905f60ff403780cd09f92c763ba876b197233e454bc7d3152106e6273862d0372081a30dc61b06e121de1288a968d1b0f943c94689963a11422b5c3db07891496344868d06ca3692252c36d0ad50a364298851051a149425246e390ee1b8a5a3cc871519095e141825704fe2a1a5a2c3bb0481035e448888901ad2d0e3c4872896831f045084b3f813a1942069ca2f0816034c1c54b3d94f6290424e498794e615a44c3496b94e61fe453989b912d52cee49c87c70c752ce666d8cf0820b26e40824b37953a29fa4b5ca6b14e6245c2b489bd02ca25aa59ac12510cd2cce3c18760912b277444a4a29948228a2598c065039a071a597c2c713a12c865908a6e94971dac5254b2d948229ea595c5cf127a07e2525c6b11495075653887870b9e0752031c06306852ca6537806f164729bc0aa8b21898e0bd23ffc4050ffd1fee1f984c70ff61712465c3f3058a0d1a171c8cb039e2a140ef82e2963f36643af868e816302c453d4b1b85d22c6a582c15113bd111e491844695e3059414a4a7d822e1f6c53e8506903f127c40f432f806e0cba39cc96905e612d439c4aa389ce119a388ca7307d6012c38843a389ae0e8c1c546ab8d562c12492c5690d8901260248924908f09c44234a2187b61f8a4cdcaf114e5253e3df899a8ab70bfc3fc855a8abf01042af41c394de070c55181c4912b1f6c510850691271bc44a7451d947e224c44a847d05ba22fa12ec25d0a39247614887c7123902c64ae80b095932b2453c4b138c52000c22849f593ea054c14940b1940e119a04cc099016219422a0c54114552c3e273898096170bcc53d4add85de2b72316c4e70c592b5e15883a1071517162e28292958f07942d248d384a61efc12444d58b8e135446946b98a0219b2201c4030d723822561ca790b8e236c511887b158e25b2515c2930a922c3a2efc1570bbd286652082f30f9527265398ad70ca924c623e8a7a8fa3097c3e848c380ba0a3a43ec9e31596043a3e6c7cd14e115b61eb893086470c8c64882d705b231ac5618c9289d329c453c8a7b144613a2258c4af0961013e5358a730ada013a434c877145520ce4618a728cef04c433b455f802221a228fc1331625049e093855e851b0a3428f427590ee09d22f4c7870bd11e7e3e189c888cf29ec3168b1f08cd1de617f88328ce70b9c339450184e6140239fc40716151c7e17e871e842f1cfc10b45ed94061de22e9c87d0bd911463cf8dfe8697007400c8506803f008c00f8506818f139c2e98adf1431030e06180c708a100c61a5803106812ad655a8a72893b127453d4b1d854618a258dc3f3069127d60e1802f13e90d261a48aa3069519063bd864096330acc2934b1784c61dac122478f87fa1e3a111c12304452c564dc856909192c4e16e89b916092c4636e86c692631d9c53983e507b629ac5828569117a24c430a4b0f8562110a3cfce01128a1e7a3d1c50d0f45230e15688c301ba2642368c2b30e250a9e153838c82530bec587412594de09ac2cf4123824a04a4091854884471b441118548961f13044e04b058cf6217206bc50d01ad2c0e1fe806f00ed05f620f850d05f605f206bc2fb149d033e06b80cf08ad2bb61ed809d07191a2e0cb848e8cef1a2c33b4aeb889210f256bcaeb0c7d232e0e581db05c5136e26d83a3119507760e681dc8abf1ff416a855e936f094c4db4269855610f2003c269022a001a55dc3fd079500be0e1802f05e92abe57f8a81957606f2508c3db1421290e0ab82f4938f271c53d4383898e01bc1c189d0946f21e41474a2992ba28da513c081151e0e524f5ca7b148a22244e3c981164a21924cac9ed051d20ce1648833068119ce16386728f971ac43e5481d904220721e9c3d30a4505860b0829285430a84161442f85260abc21740e194d6011c08680e092b7) (ReplayFast.packedGroup 6 0x288c30a82d30cfe119434d87290baa0ae2044c755011105065458a7681131ac401b8769011226e40a04089811209cc038803714f229ec5388a230b5a0bb43b88a7b1122101414b888285db26e401b885d02a229ec53c8a710b5a034435587f10ed215a4363807101121e0c3c48b150dda09cc176818701110bb625b86df05da288c20f81190ad21da4183827905a60f1429985d50e52121425d82b885db1da451c8a0311750b4e48f88510c2909e61f683db02d109be02b80fe83db13dc16941198bea09ba044c76914f200dc06886830866054413c86b10ad226e436381ed02822c543f7827300e229ec0a28a4105161bf4295873d0ada022452086fd11721fbc0a287c304e60dcc1ba8119116a29ba08cc2f50bae29c420285ad052e2862044c119078a0f2439e82b3061e0c2c18682ed091e16fc21d84dd08c610041fb879903b612dc11c88b50132022414941199056270c2f689b90d621fbc2b4876909f218fc48f869b056e175424884e30e0a2abc23282b88113046404442798bea29ec137ca4516b9051635889b91482268a068c0d114f504ee17d8b7c81a31d4c53c803714e21e1c1fe878901a209cc03887ab160604ec2638a8102aa0ff411e85050a161c6c25b8b35161a073c1dd83af0f82014c27a413b94821da40988569137214340a086c70a560c2445e84eb0b5a273413c8aac81a31d4c53887870f12290401b80d10be222e42be83fd09d6273442283d50c322684137879e81a329c43c38a791446034401b82730ed201c41fe84ff02e214043d580770e36131c5948b8d166a11dc00282c5161a1e5c1a182fd0f8228bc202805700a62b040a284f481a3290401b8a7904e61da403881310ad21ac44dc81410d8e29c43c38789061213ac4e687550b5a0ff4068807712ce09e4556818709e503464dc86b1148216b41fe864f00ee268441a84f2806f29e453884550ed210fc06887870e3629cc53d8a4101620acc13980710eaa08f42d687170e7a0bcc09d803706ee0ecc58780770202258c0168548806f09cc11e84b70ed229cc1eb82b309c602044b184630a92289c01b832703b91c5e53c8a7b144629cc1eb8a4101620acc23386d30e6e10940ff80c68bb31c5c144443f94f629cc0688a7914e210fc4b388b90b5a25a414882970bb21a1420245d994e60f5c562445594f6290422a443f94f229ec511871b07ae290405882b308ce1b4c5518737018e07fc1c6413f895a0acc0c8819f087e0fa418f40d194e629c42ec8a7314f229ec52080b114e20acc3c38a2304e61da403881791112279417984e50e7a131c09f813b07fa258c27f838308c6034422489ad14c917661eb83fd05d20f2c1b98375116a176222ac751027e1ad42d6819b85e62d8a0b0c45502c106460cd8191096d1c86176872084f309e43cf475d8a021d7253eca9910a91d066c58b82870b2a2453e83848bb31e1c1fe82e904e617643a081530f1e1fea0acc895151105060ac81410d8d2e6654485a687c72fec31c411b8a92046c1f146838d0610ca5cbc2fb0f95220e1798b3c8db7220c3b886da9707286c5c14b5196a20a3a0a2c3ed028919a60ab8668972b270c4d789a28ddb1a0c27e45658d061bb20a2c1450ac90be63c482f88fd711c43d546c38fd61b0a5aec8891721120639e8481095e162252ac4e30fcd27de5ae89f690ab2ae442a8a54972732e45bb433385660cca073ca6b0216039a5a6c9e313fd2bc62ff8cb90fa513ce17d84f293eb2d34578495b9b1627d2089ca6b022616d4310480194f225243f4467794f211c433b4521900222744ad416994e605a42904b91922e21621becd8d06f92e3e0a0863e8173099427d40b3817202ca5c6c4c716e92e2e0f1833e8f2b131c03783fd0f290b0e147840505851b0e3d886c288ef19ac23b866c93a7274c5398356971329ec4468864970f0e245c08690808f0f7c0234b85912a28725c1cab914aa2e061b28da095ab0d1c56a834296ff22ac6ea434f85d60a3a157ca73069e0aba529c66b15fe19a227ec9bf1249066600b80150f8213f2072c1c903320ac407284388f970bfc17487ca86db0db45298c7f094926ee53c85cf137508fe135823e95032a045374047808e0caa510c0a714412c462b38b1096fb0ff45378b0309e52dee5f18b3a96f31dcc5434b778b4e2ac44f74b7594de01bc13581ba969f0f6c3894b3b894a31ac1288a6096572a3442482bc959724244824ac7943a21241bd4a0f83ae06f24d3c7c30982269a123c21d048e18fa474ca79081e283a15cc2b911d2239414a49bb94f225244dd4ab1999a2872555ca730ad2245c30a444188822b2c21e42bd857a294c63f8abc86030da418042cf96d20b3a52acdbd14a929de6de8ab08d2336f434848c79b762ac2292c8c70a49286e4638da6914f229c29249f5914e369a1b7ccef06dd27be6778a7686470c8c662400b8646002a16bc2d71989215e16b8cc68b530b5c005437b86f616a21c2c37b19850db61b683848aa70db42a942bd857a0e12329c8570ca50c564fa8a6e86230c4418a491d969e29ea3ffc0170ffd207e20f881e9003200448e43d395920f4a4afc7f9155524f649e8a78910f286c53d488585d2257a33bc8871675111e2238a728bef2cac53c455f91122322175c2eb0abd0afe099867682df0afc2fb414382de050a244c2ff0911))) (q (ReplayFast.packedGroup 6 0xfe408884fe87330e641cf8a84865b26cc4dc84af0aad0a963c483f4807729e401d871b14e103ae15880ea80cf072457d8292807700ec033832d14e1057e1598405051e069c04084a30a95019e358826b09d6019c53982b314f61b9c01d8a79111229143b38a7114462c3c0bf82b900de131c0af806714e60bac0c0823d080a22120afc2a509322cf4413896712d2280c4fe890b0e4e1e24214815f098e01bc135846107fa2bca0afc4410cf2054425787d70d96057c299853d052a24b40fc417f8e7a2192033c0670216124a033c17f09d600ec53d8a7914e222245228b0f083e09ac0c3806f09822dd4033802d0925019e358829314560ac403342bb9bd216a2145c6a10c6d065615a85fa82ff00ec35889b914f629145b789690a5609ac39e87f9099213ac3b38a79111229c4587817f00de124c1fe810d0216058415d806f058a113c1638af3032a0a2a15dc9d1077a19fa145c1bd116a0a64232417f807629ec52286e70ff21ac45b78969137214ac485876314f22224567872705160aec5ca8859121205fa25fcc93112a1aec405448790922d1a033c9b90ece15242b384bf14f2058414989ff0efa001424382a500cd1a6e1c58ad70fe91a6654f891b13150b3e15e8849059d1a0e57e82928cff15241a1845702a60a4c51788f48acf159c4b143798d4a0de22f6c8070bd9056655c8855026e0562330c7c70fd116a62ea8df30b5616a4350897b0c6f0ad430bc8070bf70b7c2f6ce750bd917c62d5897b0d42201c1bcc2b51cea0de42f6c3e7049d0ec61d886a28bc7244c35145d79bf238322eacdf70d3116a66fb8e0c87cb16a430b43c98b52178a005c00b0bc50da61b485e2856b3a9c15a424f9d4e093a1b8c0ab06e106861f2851111e60f22072c1a101c906e628881b88b7f2d8c53d41d783ae29ba169c2d314e50e1615e83848b3b2e34537458585d21e522bec0110ffd031e50380c6891f17c4247457386e61c82175c00d05d50ffe129870514421b1211ac73d0e8a2a8c1ba8aec83a3094c51041a790da0b0a0a5c481087100ee53c8a7103a229ec51186e70b9e1e1c335803b14f6288c52086e706ee1cdc2b989810d3e1adc37f889280771cc429881570e360f6c52088110f2608d411e823b029615f453c8a71102229ec51186e703a214c41ed8a410ece1ac44dc803b0d3a2dc42fd873716c61e4c14d81a70a1a08f4116804d0f960e9c1ff457d8ece1ac401d8a7316e217ec1598aa316c62bb414d834e8297204426383db14f61c7c0a58b3102860a3c04e8b3f10be01ec14982b1019e109439e84668ae729ec5118a410dce0ddc39b89810d3e1c1c39c41d194f229c438d81d114e62dac2a0456d883e150e25f848483a329c453c83db14f6288c37384c707fa01bc40889e908e215b412c847703a21cc42a1456d94f229c453d8a230dce1ac44dc876707fa27a4238826b102201bc2638a710ada08f425b8a5315e62c4456d4543829e150c495456d84d601bc1ed8a150f260bf41ba8405116a2c8a2b2c25314421c3a2a0c68516cd14d646e8ac882c3131c0b040eb81d623d20cac867032a1502280c2b10a0d13e66ff8e010c5223ac29a42cf859e2a3227ac92d159513ce2848696867b0cf419b83ca866712b419944eb81a229e20f5c6cd02be07aa26ec1c10852055c139884a83af054c0eb88d0823b173431d406180c2047428b42f98f1200220e8c3fd09fe09ac581862708e2131c0b884dd02e201bc26386e714f229c45118a53054a17b4395806f04d6131c0b88b35096e2c8400281d10bbe0a5401b82f90b39137653982e90f2a2cd226bc2e9136912ee15b843c894329ac2fa86b112d5123e35788f0890b127c56e446585221d2c2b081dd14921b1a22ac4e51395110e4178bfb0a5e2b1a21fcb850d2905660ac892e85a31f6c4ee82d08877231c5c08a7687ab303c3308c0c878b018425b430b8d6222e4185432f824e2862193c2e90f2a0a4a187c7c111850c2e4b482f30a9a23c2184c171166a26e4418430799ca1cec6714139804600843af4137826e04e44e942ed8032006c3af40d194f61b9c06842d193b6141a15cca7300960fac159871115a228b2152ca710dc2171c3968a5282b7056c5c7427985f618da137cb7516b507b648b868c83bf1a9c6ee4191990e2caa068ca41016102260c289ec808f29cc1748355008d0146028832e80cf1f5c14a40378e9e0224286875300ce29e4538878701122ba405880d1006e09cc038823d0a0a12dc0e581cd063e1bf40c881a50e7a123a033ca7914e21e1c53d8a2301122ba406880370fde1da405885ed04e601c421985690dfa26e423d8b9502a21cf436384c9105604fc11e8505096e019c0ef81db063e10f426b845b054a0fdc5a187eb14a503ae075844281131d4c0448a7a833f0ff413787c081131d540444175802e00544368ab6827f0adc15989c881130224068803714f201c409f8573033e26e40ba419f8fde28642d68a70827f00dc4dc8089027e00dc53c80d100e205d63b482730ad205d40f684a102321fbc25f841f03221b6c25b8add06ea07440cf82790aca285c17082d10b0907b633f86cf03a212da09fc0370ad202240688a7904e61da403885db0fde26e452085ed028a1bf45ca852b02e20a2c4158191096e1cf44b481ed039607340e881a514e204fc367848f0f06) (q (ReplayFast.packedGroup 6 0x29e201dc0450146033c5388a790e3e204404e85cf14f6288c372803b04b205c4469804b0e62267204ec26b1605012e0a784e30f7e0832022c0cf14f629c43728a7905b602c407580d90e7a012c2638171008a0b140e4829300ca0272022ca7b14e21b9451180eb008a01942718a2a813b29ec51183350af90116408871f07b6131c12c817114f62b540d281cd008a0d7c1b1803d01d202741478155028e115c0e3892708be12ac13241a58a920a4c515845701ba13940aa889116a103ae263801b004601bc0b8806704d5036653c82db019e29ec53886e502fa288c39b82b907fe257a025ca7914e229ec51182db0dca036444484e504ce1cf405880cf0572131c1f2817d077e03ac5388a7907ca0efc53d88890a82099c4b388050dca033c12c8171137211ec2be82dd0d8220042fc85cf07f220941b8804b1199036606c8a7b034a224450841a5819e29c416d871f046a29ec53c8a2314e605f43f783ff12ce1b9440881710a82208c23d82dd053217342b240d994f60ccc4b4896714e20b6c53c80cf02fa1c7c11a8a730fde26e406c8891111e12d416e856108f620b431f82b7169d03660678a7105b61c7c11a8a7314f605f419c833312ce1cf419b8a7914460f6c26386e504b205c42a0882309ca11ec16e82990b9a1f0423b8ac909ba050c0aa8b230e0e03640d2845704da08c4338825d04450cd62e784dc866729ec53882db14f2288c067817d0e3e08d453987ef07fd08d61ed8a7b0dca012c1748a790162288c25682b3066608d419a86070f3a115216dca7b0076033c0b88511147e0b6c38f81e1154d108e0e683c584d60f121ffc9b914f6268440d86ad08550f9601d84bd019f0ffc538842314e61ff43fb8a7b019e0f9439e8a79123a223c275442387b6033c210842307ca1cf41a7853d14f10ffe1ed8a7114f2033c210842307ca1cf41ff8a730a7a0d3a1ffca7b0e7a288c40d841f111e22343d043e584d6033c210803b0a2213ec01d8511030a222a1cfc2dd119d0cee73e837882b31a5c54585ab02b10a6e2868511133d099e53d8a2304cd09e6356851c82b31a846ee82b5144a0562133c3e514f505ce2ea85ab0d4231ac73e85a9056a377416f8ab5049e0f9c73a880712f61ea46ff8e0111ce0e8444a8c7f02e507ae2f786e282b717cc3714111931a2d72067ca7914e21c6c0678a7307fd033e53d829b12d2259c59380cf02b60a641ba82f305ba193c088850d04f104464dc84c90ac229e4538871b06ea027442f8015001a29ec51186e50076268c0f5855f0a16141408885cf0676267446941118c4e04442be826b00ae0e7c12484cd13a907ae53c8a7b14e2288c4dc85610e3602741ba8013001a1b94272833d15da27f450185dd056e0ac42aa863f04ce09dc2be85cf08ca07dc3b7866b0e061bfc0f5457d84d601bc1fe8af282b729ec14d8a79102225a40ad84b5052e1a14147415b94f60a6c53c8a71102226e451186e512ce033c19e815b0aca173416e456787fa2c3457940d99022131c1ed826b00de0ff42a5810115e60a3c3e08ad701b20e9a2b2c4c70d0a1c2c147866b0cda01b457f454b84d62ca22a0ca791446210441e87e912010ffe2a08b6a85370a6c1ff854b07fe0a6c14c84ea8a9729e453983df14e214f653d86e51446119c39b809d118913ae4dc8a7914f629c43728a2308ce206c44682dd02b50ffe14d803b0a22120a14dca7905361c6c538429b85360ffc135803b019e144427d442b911e223432787a087ff29cc4dc8a7914f629c43728a2308ce206c447888d05ba056a19dc70107fd0a6e53c8a7b14e2288c1f28a7914f629c451186e505660f6c067857d05d2131c1a784850536055459785110c5a206c39b8081111e22343ce84b5065a0b744d087fd008e09ac2a482f50676115a1f2ca3f1112206a067ca79019e1c6c53840cf830206140678b6714e5047653c8a2302390f8e2c48aa306590f362388ac8867b25d453d40cf819e29ec0c48a79137229c4372882702b71c342b2415985be25ec2f64123849e0b7a067c15914f2033c38d8a70819f1fdc53d87fd0dd20bfc4dc8185157e06040c4840507b61e6c30383cd0a0a08dc11484c70e5e22d414c8b3f013a193c179885f0fc619ec098842b00f61b2407187d902ae048c067845705260cec507415994f2056438d8a7082b313ac0ac83db0302061420284eb137206240c38a7b09de1f0c53c8793108620b4420883d10220cf428585050a2208dc11488b50cde20d414c8b3f013a25a4179847110be1f8c3c587490cb601ec30683a101c61f64091868282b300ec0c08185080a0f6c3c9850b0a0a08dc53d8811116a2cfc04e885f00f6144c4dc8511106a0a641798187031228c472a84ed1cc639f467c8c7f1b0231ac16c8a710c2233341f284d314f229ec51186e51b3237545a388570bfe2a445a58a0d0a12056c55c81390dde05643b78abd094a0f8c54b415b98d60b645a38dd51b0237a453c8e13137217542d485ab1bba1a8415a82df049e0f9c73a880712f61ea470088ed0dde2a2c6d08d8b125e2a2455e84a517f62f945a78775137a19d415b815b0c51144e6488c9312ae141c0ed839889d729e4275871b14e113ae0c2818116cd128e27b8586890f121c1b6446d9cfa0f9a232c7850f1a2a1a230ca730fde1f3a1fcc5b308d90fd652185128223) (ReplayFast.packedGroup 6 0xbb46cc8be30aa632e41f28d8119f2134c347850905ae31ac1b687d31522283455c8cc101ba39f4055834b09da398c15d8ddd151636846c58b7718fe129206ec2fb0a1a143a055ca7314de26e45358569009e02ec06786851022019400184e3098e144406e81890762061455f88b5080a1efc58b809f0c2607b43c9886f032624940ec81dd08e20f440a88177040a03c4422840707f6122c1648ad506ce0d8c302816701ee02aa078ca73137215a403284c7044e185415b836715aa06f42268aea81bb29bc1e140cf94e6125c53c40bb9baa013c1768d9917c6154c65c83e51b0233e4269868f0a1229bc3428065098e13b472a82d717f60ff44ec8a9d04d60b3c27f8e7d1bd233043e9803d15220d14506819f0f822ae42558ccd053217546358cd706f605bc6ee8df30bae02ec73e84ed1caa398c06740bb8176384c73182ba817709ac4ec83c1102e06242cb40b994e61fe44dc8aaa809f29ec18a8a6b009e1a74538404f809e0acc18a84e314de131c34282e910220f5c06c88b5051e01b405d80a501020e8c1c583770736021403d80dd06a602e428283b304ca042205dca6f10221a1402782b307ae0364147806d121e0ba427184c70a9202ec0a6843906360d141fe40dd868a0d1c20382c90fd229c205cc3e90171033e2888a3f019d02ee465829280b32224511851a809f29ec027831514d61a74538404f94f60c540278a6f14e629ac53c84971c2637a45f1855319720f946c08cf909a637542768e5505ae016463f848680b306640c788b50786251467c8d811b3232e466087d315222d2c5068509082e25144ec8e7d19f2398c35082b505be093c1f38e75100e25ec3d48339199a335a027ca73062a29bc53584c70d0a01bc53c849713b20ff40cc826b09c616a42b489b902d60374011804f0e7a13ac02c82ff05fa1f041dd88350f7e09ba02cc9b90e7a13ac02c81e3013e02bc11485b080b3066445a85b0809f138c08784e3169a29bc03783fd04d606643428a73098e29ac15b8aef086a0a4c0a9804f05fe0bf43e08227080a1efc04f81ed040a02bc05a8229038d013e2718b4d086a29bc03783fd098e2bbc539826b0b5226e453585690a920664342847906be03c42858505096212cc02c804f12f2101414787bf1576027c10283ed043202ea0c7c3751715037614982c5161a2b5417f82fd0f821fcc06e8405013e194a0b5ca73137229ac2b48a79092e0ff41358511078626ac422818903c60dd4309840910de2c5c0d084711276064c0b281d9130e05dc2ba82950cc605ac2f386330c6a063c25a863c862b0c541598a6f00de138c342826b0b0a066417483d707fa11e406c8455121e0c6c206431594de09ac19b8a6f14f629041fe819914e601bc535809d0b5212842198151062a08e411585d111690c5603783fd0d0a138c26385ed047608b410489df013e1f0458683148bdb0d7c5cb873d0b3a22da2e8c09f13bd16a634284e3098e0ec42e8433794de01bc27184c714d609ac2d4819907fa2c0c19b85ed045208dc45a809f015e0a4c1588b0d075e03622f6ca6b14de16a419b868504d62c0c1fe806f098e16c41d783bb0f82067c06c8aef04dd174639280670b671f0458645b187fa01bc2638b0d0b3a0a4a19bc68507fa09ac539806f098e0d7c4d58337102e21140cf837503121a344dc8569162e18543638af7030516a65358a6f14f629cc4ec826b00de131c1fe85a916060f042d88b0d0e7a16cc0c48b6e8b67167414945b180de09ac27184c714e626e448b87f9044e2aac15b810f030516a64ec826b0332205c0c48185116a1efc14c859794e629ac3ab816d04c62dbc4e7896a8afb01bc2638b0315ee22da0c1c07703050e0e037838300ee2be20c1c18305251286535876b094115964c7897687d309541f4453d93f221cc293ccb916ee27e428ec7cd05a109e64dc827916dd13ae40b83fd108a20d2266ca730fee111a195ca6b14e6248c2b481930b5e16dc16e82bc82df36644f787dd02dd0af653989b9137a27d2136ca1d04d9073665c8bfb057a330466b8be3039a27e44f7800514b22a741bd413d8cbe04f2019c033065512ae1288a60839b0af46608be314d6335c4fc89ef060e0732234c40514a911563c7837301010f0e288881686230ff426b40c985fe2c32062c3fd05d209ac27d8aa507861cd444888b50ade031406484e706220d22166ca69161a1872136cbfb17c629ac2d8826d059910361c98549133217421fcc8e314e50f9616b83c887ab21ec28f82588763138c40887250255088e11187a8871f0f5c06c436185f60d7a05dc43d01760adc1b0864481570adc05588b1071d0d7e1fe850e845f1edc1174335866a04b41af4135826a1bba1b7c25510b504d609a859686bf28fc1bf8868845f08bc33243399572215409c82ed14b227e219bc4e30a1e1c9440882fd0f7e21da19aca3f14460dfc43486f305710cce2718722865b1bbc35442db87122e1c1ab884c8573147c531428b95620dba136c3d5166d08d611a8a7284bb126c411425985e6247211ac9b91335088e54e83d50d1106561d88194841b173456441cd8b2e0dea0e4c6470819069608c8a78828f0f5c1df83c1065903ae4198af481b30dd429340cf9c2617c2051ca7b111227c2022ca7b14460112025ce6308d20a2a022c87b08d500ee538803b0e36))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc1fe84c709fe2dd42688a71199a00b405f81cd08a2362c3a086930f5205cc2d5897b181e048402540b994e61fbc2888b5d017217cc2f782f3053620b204bca6f13b1016e53c805b14e629bc4dc80030fde205c16584ef0d0a06142028a6b012e28fc0888b6e812f29cc53585690006019e346882d0c29016e53789d880ab267c4dc83c3031213ba027cbe3094a32e41b68cc119ae09b2001ca7b00060ccc53c804f00ce015439e805b012e101c0648a70812f29ac537804f0006019c02d80bb018a04d4282850b00aa10843428adf0e7a0ba4263816706820b242258a71041e0d441a9816b10f61a7451187b908b2139c239826500ca08241058249029a22d404b87fa819321ec2e787b912da228a062c3fd14d629bc027800300b6131c17480c50d0a0d140b340c5866a29c205dca6b009e000c033805500b61cf443d82e914e20cd42e787b90a1e101c4b688a280b729bc027806700aa2b7c39e800310f60ba42638627013a01bc1c983fd13a211c42e2847905921134225814d06a60d4402d850b0a0a083c584864b09ce074c22d84730f92148a02dc00305d20e4c1fe8a6f098e013c0338055013a171415189d10592189c238826b0e7a29ac43d8a5b14e205fc51187b9018a04bc291863b11d223ec58b88a102b901561fe8a6f000629ac027806701760324163816b14de000c02780bb01920b2443d87c908b229c43f480550c6a18c429c88a512a5015609e850b0a0a000c1748cb914de1a14027860f00ce29ac26384851bd202ec06482c9026a059c23c820f058e39f443d8be30aa60b5c635836d0fa60d5c6cc869d0fd233e431a863106022a44347850900b6395470986930b560d5c27680551b06283455c87a912f6178c15a8e630c2d016e48788b50662016c237416b83ca1efc538829714460ae20b3c06d01e104f65358a6f009e000c05d82e90a1e04d619a8a70819329ac537804f000602ec263868505d20d0403680c901e3101426b405586320c7418983cb143e015422f80650415032619a8a708177131c174809d0726171443e84e280cf000c51f851105d20d7a032c24d06dd000e53d800314f100f653985690eed000e5358a6f009e00f4001817110f603245388a230269000e033801b003236045f1855319720f9416b8c6b06da1f4c3438b1f198229ac5378a730ad2013c4dc84cd007a125c709860f00ca0bb40018923098e13b46cc8e5503320ff46f480bb030e061445a8e7d0f7e0a6407882630ed62c744378cf9141a0e2473186930b561a8415a82df049e0f9c73a880712f61ea44638a8b1b4229c46668d8b07aa335c4fc87fd04261f92078ca6b14e615a44dc84cd1246064c19588130b6e0bfc3bc8295081e20dc11740bb833229ac539856913721334067829903c60b74078851101761dac05540f184d615a458b80ab83ba0f1201ec06714de01941fe84ff007a11e40278a79098e0d0c164887b0c4e11c4204852314e60bfc5358923044e227a033ca7b14f229ac05580670d3a29c2033ca7114de019c0b88189030a2afc0c38e7d015633e40788d991b022f8c2a98cb905ae31ac1b687d3152228341f28687169629cc53584971c26013c3078cc10ad226e4266892309da39541ea8e630bce1ff4109855118fe151c25285a716ee362c16d8de90d2616ac35082b505be093c1f38e75100e25ec3d4843b02de333450e40f18a2228ec51a8a7114de29ac02784c701e22c5c3df881081e3173c5118a6b0a3e21ec53985691372133449188130656064c2c982ff0ffa16dc1e9825d115a1512055c04f10f629ac5378a7300ce05c42b489b9099a2afc0c281891246131c313806f03320ff45388101116a1efc14c807300a602ac288822904b2082c096878b0306054c05a81bc815729ac53989230d022c5c09e82bc80cf29bc033804f14d629cc2b489b901561a7453840c994d61a7453840ab898e027403783fd04d616740c18293019211fa033ca790156019c0788a6b14de013c5398a710d0a15a44dc84cd07aa0a5c0b3413594e209441358135107e0a5c549416789c62044392828e826b06643df84aa81e329e4537804f00ce02ac05dca6b14e615a44dc84cd033202ec1ea8a70817729ac53985691372133414b87fd0f7e0cac131846e80cf02ac537868504d629e46f480bb07fa01bc03b84c70956019c0cf8b0c817733346cc8d8119f22f8c2a98cb905ae31ac1b687d3152228341f284d3169629bc4ec8e63009e183c73e83fd00de01dc5fd84ed1caa07346c582db1b421a4c05d843b0f520e0435082b505be093c1f38e75100e25ec70983fd00de01dc40b83c10b6102ee65c8be306da330466b8d8114e629ac0b78a8b06f604dc09a40ab94de0f0a027ca6f098e013c03280ab06aa02ec15983d701b222d4067c685061d02ee16382e7068d02ae53d80ab14de013c5358a731022131c34280bb076208e411588b50866027c58240bb8ad21dac4dc86b103ba0194271830f03c61c9404f843302a2080c11284288157013c1768dd51b32360467c8be30aa632e416b80f1076231ac1b687d31522283455c8cc114de20440c287bf030e39f40558a6b0176033c70983e509a61a3c284834b003213b472a8e6318fe2dec2d385271b1636845458ddd057503c6537804f0d0a2044271830f0e4a0ff472a8a6b009e02ec0678e131baa) (ReplayFast.packedGroup 6 0x247439b80fe827b267c10682f2819f0acc271826b087a20440678b030a9104860168a6f0b3a0c9a082c1fb015103fe44782dd07c502ae016800314f202e4537807f011209ac44480ab0e7a1d1414b818500d2205c1dc8a7101fe288c33b891c815702e405588b5102102ae271887d01721a1443683d7056609ac40b83bf01022c640288549116e0484054c1ef0491014602883c4811314441e18a3f030a06040ba80b9051d01fe4dc80030fde01fc5358569015202242868a790156000c03f8a6b011202a4537802d14e202e453c89490a1a15dc3f780d9017e1cf44b485870bca12d408e8105059215cc45a410594f2173c34280b910da0f5c15984e30a1a26e42bb87ef093602fc39e89690b0e041425a837100ba2dca082ca791446173c1eb82b309c602e4342850d10fa025c5b2888f06e21a6c56440d994f225244468660817f1e84447891c81730acc1c7407f94d6022403f869d14e101fe5378003005a022405489b90fde29e45358569017e02ac5378003005a02240548a6b0d0a29e403f82b307ae0364436804e815702e4491887b156617942d785cb032602ac4a9877b0ee62e544d1864d0922271456640bf85de061c40f40b9924615a42c380be815300b41998003011200b453780a914f228d451d8a6b0fde1cf420f868501722acc055858d020a29c205cca4105660f5c06c886d017102a653c8a6f000629ac044802d164e28d451d87ef0a8602a455980ab0b1a29c4082cab310f626e42bb8a230b9e147c24d8ac90522170415f87730b2502ae53582dd0a3e29c2054ca6f005a290434282b307ae036443680b8812f173c511886d07ae0acc35682cb096a200456482c90f8e15cc16e849b051e0dc402e869a811300b41998097005a000c5378a6b0ed602a4044802d14de107c2a140898dfa133c21986b1020a1cf43e1815113721ac43b58569034a170c192830d0d0a02ac0448ab682331bec44785a48153290404bc02d066629bc3428003005a02a404b800d14f221ec27182b307ae101404f8613022310241cb84710a6902fe4dc87ef133e1e8408c86d8812f29bc001802d015229ac0888a79156621ec04b873d0e8a0a5c48e8a70812f29bc016800314d602a408880970d0a21b405f83fd030a04d205fca6f005a000c53580a90222025c342886d017e04f44f6805d064a287c2a4809c827b29bc342802d10da0ff409ac3d7080a0f2a04bc9d914d6025c53c412183f607f422041198f5e2072088c9b90d0a09ac2888a3b146a0f0c0c282cb14f204440f18b17137a164c06441118d0a21b405c40c994f20f5c2028613130611c4062c96d14e102fe1548321132902a653c8a6f005a1a1415983d701b221b453580030152013c4ec80b913721fbc53880bf0e7a1d144cf8589052e1ab425a8540817f1a1415983d701b221b4271826b10fa02fc03480bb030a27b402e8325085d02fe14784050ce502ee03b83b30101013e027881681531a144ec82b307ae036443680b913721fbc271826b11122d742f985ef05e620c441a87a1102e00043e383b9077e0a3c040839505e201a402e832501521eac1498471074212e205cc511147e0f0c027c185156d00b60168a7a80972b84538402d94d600b4025869d14e1012e53c8003005a29ac0258a71009e288c53987ef007a2acc2bb887b0a3e2a4c1cf88211375012e53780b909c61c940b8868504d6012a05cca791baa2f8c2a98cb907ca360467c84d305ae31ac1b687d31522229c2848cc114e629ac2b4804f14de000c01684ed1caa01fc70980b90a1a142c2828e7d1cc631fc3f789b9094a37a405d40b994d6000c016804f14de02e205dcdd51b0232e45388ccd19ae14f46c58741057617546ee85ab156a1a8415a82df049e0f9c73a880712f61ea46ff8e01128a144c1d08247143a299a05cca7300fe1a144dc89ab09d60a642c3407f8bd62d72027c51114de1a14539800314d6276440b81850fde28fc59385691372101402a8066805b29ec53c8a71017600b4539800314de013c05c84e3029e1fbc135825102e208ec03f80bf14821fbc39e8adf02fe2e24184888f05620b540a540bf828a1f0c2cf85a1145502ee0168a730006138c5358119009e29bc34287251355013e05c802d1482000c53987ef14de29ac21985690ed6051435889b90dfa054408287c30e7a02ac53c802d14d61dac05c8a410d6229bc53980030866054408287ef028a1bf439e88b913722c542b48169124629c449482d3138a13e44e18609199a3754731826b0942384c6358de909c636045f1855319720f9416b836d0fa61a1c6608c7f017239f42768a6f1caa335c57388a70a121a4c2f887a90e82013c1a5857c8157138c11e822d0476075c03f80ab116d02e653d8a7914d600b45398003023214341b0402d94f629e45358003005a21ec53987ef14de08d401e889f0c4e20a4412865c812f2acc3f7893902b607ac17987a080b721ec49c837f02b60962016ca7b14f229bc016817109c61c941358685009701bc40887c109a20a3c0d189ec805b016c5358097000629cc3f7851114de15a44dc8811005a0b2c45a883509de0a644b4882d0f1604fc1f680d8805b29ac72a8a6f0006016c04b8de919722f8c635836d19f2154c16b87d3152237541f28d8109a6229c28480b91c2614142858e7d0a22398c1358bfb09da)) (q (ReplayFast.packedGroup 6 0x1de5398a6b0ad21dd44c38076813f0f6412d82e0812f04c452f408982e2108a040c2dd12d501fe53782fb01ae0d7c1358b91027501de14a85b5032501c6187829280d31adc3fe89a080c31afc201405b86b2175a02ccde90ba9014639d87d4809f016453c4049903229ba016c8730a39002653986810d1a1d32001ca7b0003000c53580010d3a29c2001c00300020124537802d0ada013c5388a7910f6252453585770a3e036451185cf1526235c24d82dd05222b244fb8589057e236446a8a01113222844d7840f0aea11942b1862100122de2027c0490002000c537802d14d61444281881701550126535800100921a74538404980a200b405c8a6f0d0a21b453c83d7000229ac001807f0aee0acc2718a7101b2288c24d804f0e7a2b7c2108737123a0124040888f05ba12040758438809f32e45f1802d066631ac1b68cc1199a335c538805114de15b473e8dd500fe360c67c80b90d0a37a40008a6b0006138c2768e5510fa398c027805b01b215dc24d8a790b9e0f5c05c82b309c617ac0a38889077e025c5b283711631016e709805b00922042027c0b9009e29e45388a23111224f41648573116a205a027c86d009d016e2a98cb907ca0b5c635836d0fa61a1c54888a70a12114434985ab0d420ad416f824f07ce39d4403897b0f521d044fc858514b10146537802d0111012634288b510da230a01cc29d0a8d001e09c813717090006000802d066500065388049000e000439e80390de215fc5118a78809329c401c8a6b14de000c0168001000e29e42a186b10ed61bc42e982f900a222e44b482f306161d842a6855d00e21e0c5ca80490c49014600086f1000e00e453c8a230afd012653c8a2310f601144438a01150e14dc2e089330b46145a01cc00714de09ac000807f005a000c27182b301720f5c53c80390e7a1b4c3428adf08421d144368439116a01a4324814d009229c201cc02d07ae02e415984e300fe29bc342886d00b600b405c8a6f14d6000c03f8001000e1a1402880b90d0a21b41eb82b309c609ac01c83f90aae0ed4021840480a3138c43e82b30da612bc538896911721ac453c83d704d61dac3788a2300a20a5c0c2806905e20bcc25a84b706621734363848d15920dc436e852d0715014643683d7156e1014161823d01020144149405b87f2155c05284050716021403d896080931bc45118737144e12da021c06900ed00e62a186b1100a2e5453c88890bea24e448286d3095e268c53889c514f2222449c86f11446208c525878304ae18f426185cd10760c2a003ca41000300b4537826b000212b412881710786010c12487bf14e207940f081e30552001c3a28a79127e0112003c043029e12b40b882510092138c20283d7087202042a44001800602a40008967000e0a5c1798a7114f221ec511825d0b9a2b244514007815229e443d8a6f0d0a0324001802d000e0ea41d9803914e2000439e80c9076600b42c582c9076e0ea4203896712d202a453c887b14de276453580bb000601fc511811d098618ec17982dd0a9a15745ca847111aa236446e82a1055229ac27188a31136229452a887d008a02941498719053e018400484af0c4219045bc40398f7e0a3c27182b3013e04442ca4007815229e443d805b14de1a14016800709c60acc20283d7013e0e5c46e8409000600e45378685005a1f8409a4039879a1652003ca6f0d0a00b44368134800302a453c887b0176000c0008297000e101c01c8a70800f29bc00080a90176000c03482970f5611c40038a70800300040678744800302a405d8a7910f6000c0008297020a101c01c8a70820b29bc00080a90176000c03482970f5611c40038a70807329e43dc891d10061f1c333889d0985001e53c887b14461ee448e8ac910061f1c44e8666800302a405d8a7901fe21ec02d8a6f0d0a0324282850b13b2000c135807f005a033c436828f00020aa408283a907660fdc2c582c902420b2c1148589095e287c01c87990a9229c408a8211000e288c0d78106824311bc1268799143e12bc2c486b3123a29c2082c02d14de1a144368134819f02ec0548a7114f203fc43d800314461ee42ca88a30799016e53580a90176000c5388a79127220140ad81eb05e6220402d87b902661f1c29040c9815200b40018a6f102e02ac53788170596276405d80a9005a000c535880514f224e40ad81eb05e6162425780ff019e29e41fb83ab076a100440b81850d0a05b412682550f32138c1598439143e07ec3a2839711ba0322067c2e914de00b43428817030a033a07fc1e51241033e20283d7079d02ee0548a6f005a000c28883c3147e02ae53c8181030a138c1598175080a0f5c45a80c9013e2942054ca6f04d600b427182b301720f5c055868510da013c0548745030a01a402e80bb024102a6537802d017202a445a8810815300b4271887d14d6000c5378685015602e4436804f07ae01fc4ec80890566033c054802d09c621f405c8a6f0d0a21b41eb82b304d61f0c028815f00d202ec19340a994e229e4271826b020a0e2c342838d080a01a405d805d05260e8414b8891144604f453c8a2302a21414285868509c609ac40480ff12d2264c4be82f3096a1734564813f080a27b4034805d066202ec362829304c602a456b413f932202041ce83a507420a4c17183c481ff2024401849b1446) (q (ReplayFast.packedGroup 6 0xba41fe879d14de26cc4ae854d0a8226a2032c39313a2066423c82c900ee1414285820f00d20f2c1ba88b5004a092417a809d00ca1124227845308b101de11f835f131620d2034ca6f04d6262c49e88350b3a0e0a030c9d914dd009653782f503760554149886d004900d64a382a4801326e42c7400794e2001c004871b14f1001e0308007047637545f1855314de31fc24388570792360467c84d315e22a444538509199a29c40378061000e29ec2888237046201a400481e514e629ac1fe803518d604c42b4877513721294731859d1642055c53c80b1144601dc72a80811c2613b408b808914f629c451184f7085a18e432780c900fd02265fd8385125e362c3a08de902e501fe17983fe806b01840038a7b14e229e451185110012079405885050a160ff4537806f046e08c404484c70a962c8425b881102ae072c01a8a7b14e2288c004800703ca173c21684770c6629ec0f287bf0e161c2414b873908cd00d64f4809d033e0c7c02b8b35051e032c0e782c505ca0a5c01a81b901c901865358a7300fe01a40048a7900c229c204bc7c106bd01fe03f800714e229e403b835f05fa0bdc3df4081835207a435c851480ef29ec0048a6b04ce05e44b3807680ff29bc5a44077801229cc53581310eea2aa404040698a1a01a417d835e80d329e45358a73001229c404b81790a1a29ec5378187147e02942f9807e801329e4001800900d227ac5384069800e002411d8068809329ec02485a480d307840f187c106bd00260038a7b14e2288c00181e50012222402aca7b147e25742d24009800e07840f187c1001214441af4009800e29ec5388a2303ca000c4ae85a5111e223453989b114de002413584eb00de08dc16e842b134e0fd2004ca6f13b1001e53c8a73000e002402a8a6b14e201865378a7b0dce1da452083fd00de01a453d8a6f00ce018451186e71482119c08c8b8905aa09ac3d5861908e21f0c54081570cda212c3818037024e1c542ec8b6280d322e44b489670b5a0a4416a8127006e1d82033ca7b148217a427b86b50d6e066a030c6e7148204c435889b90a5622f402c8727111e1d7202cc6e7148204c4393864f006e0cba02aca7914f6001c53886f114de29cc004800312ba29044d8806914d62e245a985bf08ce15e416a87c300de09ac02a8a8102ae25c414440558cfa10ca004c007001205f4250400987fa0bec286850e800f29e453580770006001c02c8a73122e26fc53d8889001201542dc8a3f0ff2257424b87c314de20d43d08b7504d601bc11f85ef07fa0f044828b03059a124a02cca73137e1ec42c8405593b229ba024cb2508d500265358077000629cc53d800700121b0c3f68a3f12ba2d742f787a0801329bc4ec400794e2001c2868048800f29ec03b800314e629e400386c3137e25743f780090a22162435980be801329ec5398077000e29bc001895d0fde01545358569137e08fc0c28181080a019a003c0070a1a0d82003ca6f0156002473185050a1637a467c8d8117c6154c03b8cb907ca134c16b8c6b06da1f4c54888a714d6000c53c80bb1baa142473e8d99141a384c6608c7f1676033c02c8ccd19ae14f46c58da109da01846ee816f000e2a2a030cd991b0229cc6f9805b12f60f8404c88c100c237fc70089450742239c476851309be0cb2067c74115722e4c09c8137112900265378a6b00ee000c055835f05fa29cc135823f162e060416584fd080a25cc00440c98ffa19d205dca73137e15a453d892310f628143de84cd0aaa0972055c4ab14dd026631183790a22065203bc07714f2025c5388099015601dc53c8a6b14e205e42f980a4815729ac3ba817914f6099c4b38080814b29ec1798266813329bc1358a7b14461b944448171147e028c2358b2509ce0ff411f8249160603ec28580c8812f29ec535849714e501de03b8a6f013a189c238806f07fa2fec53c8a7b0176131c2768e6312ba39545938cf91b022f8c2a98c7f090e215c1e484d30e7a384c5358a71199a17fc511871b1522375445380dd0a1239f404b8c6b094a0e144978d8b0e8201642d586a1056a0b7c12783e71cea201c4bd8de9044605ca04bca6f02e202240678a6080ef01dc2868e7d14f629bc05d8a6b14f213dc179829714e625a432789670b0213b4731895d1caa2c9c67c8d8117c6154c63f848710ae0f24269873d1c2629c42ff871b1522375445388110a12025c53d80bb14de29e453888110b9e288c53584f705e60a5c263895d0e7a05c40a1828f080a01bc0928a610132033a04bcc6b012e1dd44dc82dd094a3664052881310ba156450689d30c52054405584cb1b420a3c2028d8b125e2a2419f82d0819f13740ce85490d1501de5358a7314f629bc05d8a7909ee0bcc14b89670e7a01dc5378a7914f602ec4088a6b09ee0bcc14b8171134901de4dc82dd10ba0544265840507fa01da05dc0bb0a1a29ec2888a7914e629ac0678a6f0955033e098842b1036288c53840c994de13fc037826b02e2131c25b811b166a065c0ce88f8817729c405d8a73137229ac2b4877514f629e45118a6f0f4e08fc1fe884507fe06240c28181137a10140d08077130e059427f8113052902ee537825102d901de5398a6b0eea26f4422868d00ed02ae55c8158814b0294535407794e626e4535877502ca01da054c21d03ea1162052c5b50391) (ReplayFast.packedGroup 6 0x1b544ee8159008a29ec4ab8c931922076c36a89dd02b221ec53885cf0232094c05383db115e22ac3c9850b0a0a056c283889501161f9c53989b90fc607dc3224039826e07e401c41658b9e29ec4ee840f110e28044b681539926054c648415f8f8229ec56983ca82bb25243d6415b85620e641cb415994e2173c53d811901fa2d3c05383db0f7e0ac442f82970a0e14b425a84db073618f422d8838813329ec538811903ca00046498c9103b6255c07f84670e6e169427380a707b61c4c1c880d50a0e136c1cd845b0abd00b653d8a710232078c0f081e50002056405d8a7b12ba39541a581210a3227745388a7f18fe32e41918ccd1672002c6358bfb157a02643c8802d075a09ac08c81e303c2007c22880011c26324c64886d51bd2056c11b823b19f227e42928157020637540678d8110220d3a0adc1e303c2025a0acc7371681040e43d840f0f4a2b24203810282af131c03787c10acd05564448a7a82a724d44a685328297127c21740fb823203ea0a3cc931922250c13041438de20464235413f84a611ba07dc49b08d502ee05d800114f629e4444889104a61e8c07d826a8277029c079413994f6046409e40bb827229ec53c850d0002094c538811913b21bc440880bb0982061c11987bf027601b42e7871d0bbe0bd209ec5a50156117209cca710a1a29ec53c8187023204e440089490f8a00042a3871d031a1bc422e413994f229ec08c826b13b2260400084e7160604de53c850705a22b0c2e38ac9014e0f6c56b413587221f644aa887e82670ba4157405180a229c2098c7c1149d049649183f082471504537410388e2171c29d810280c71fcc0318292816722d454d40ab94f6046c24e408d94f61bc408d8881148a0122003c03b014e094c00384e3015d001e055895d14de00ec12980a702360794046806d030a001c056808f098e0702003c4e7000e10744648870811b02ac4ae811b024a00ec3df82c714de054c26381e303c20794055895d04a6029c08d80b308ae0234098823703121e6c51f8b6f024504c601d87bf14de131c0a982c7014e094c059845703c6023405681e103ca02ac08d81c304621e6c02a888914f104960f081e509ce001c20e8aa6815729bc01d8253014e046c079814d09c62d5c05680b3011e07940f1812503c6138c537873d04d21efc45a84c7015504960928a6f00da06140e2826a824b1efc155826908720234257826b038608dc0c4879b16da28fc091c12514e5024e0918a6e811f024c04782008247131c0378122824f1ac4300860305e62dbc5398001148a1bc408d87370afe1b42091c12109c600040538253015e02b40914125814e02bc3df87370afe0a9a091c153046608e40e341218076000205ac525019d02b605680b48237288c53c4119944629e208bc7bf16ad04563df88ef051d00c61a48031126d008e0108023003a138c51541138ec21e0c2094111941a032a083ca7318fe26e43f7809f01322f945fd85770a3e0bcc5398569088e147c3d0410580762d3c3e882ab0f7d03f61558b4e81f714341828303092a2a5205ac0b5040103ce0f08a32805b32e4573802d051503c61b68791007632e2076c0a10216038a075c3db01c5035e07980fd01ad0396286835e81bb29f41b28ab880ef01dc5368a8281972c1c55c80ca807700ec53740d99cc6395427688070675035e0768a8481a309ec0f940cf960e1d04065c5ab0f5225ec03fce6309da01fa064c93914b9031e48b82268147288c2fb40538146014a044c139026e022421f40bf93f22d5405840bb830e2a6a005c323001502c65cc8ab113dd02ae03681c0811304e41768a5880ef0df40ef406780ce245403b407f900e178c03f8089024502965418ae303bd028e46f8958813f154c2438a6e813329bc5b48190811339d423640819b1a286a03fce7d056901de34885d480d314242ea40678d221a5a032c6a714ed0186273896f0975016612c8a7a806f0ab40d3403584ba29ea019ca4107850096282809e800f14443164003947a00d2000ca7b004a29040008003000e009453c82e907fa29c453d879d138d00065388a6f000e29ac53c8025006e01940308a7b0a2201a445c856d0e7a1ac43b48067006616b402c800080d329c40038a7b004a1b9c01b851114f2288c0518737062101960308333000d018601280d114f100de5378a6b14f200940038a7100660f5c552403394f61b9c2fa8033006e292a019ca7b11121b9c51180330b5a25dc247402594f600942888007147e0ba41af405392b223842a3402580a6009453d800314f221ec4c48a7080a7009453c871b14e100ce0bc80a4800309ac00086e51446001c15983d705d20ff4263881100de00cc188809d0f3a0dd427288b512c6126419883dc804b29e453d8a7114460184000800714de00940cc82e907fa131c03789c10f3a11e4164833d10361cf4032800d002617740788053127a27a2032ca6f00de09ac45a8b291642243c224831b0cf100ce23182e907fa02741f984ff00661522012ca6f14f6018400080070ada29e41358a7105660f5c53580b900ca128c263881100de161404e88b50049019653d86e51446206c2338737111a223c21282dd03fe162425780c680c329c40308a79000e29bc13589b314f6288c4ae83d705d20ff4263806f0b0a1e743dc804909ce079437986f500ca)))) (q (q (ReplayFast.packedGroup 6 0x4c0078017129e22d45374039800a00e453d8a4100020f7c28880510fc21e6c1e3804309f629d407c4051800a29ec52080010a2221845374043830a29ba01cc005147e29ea010ca3f14f500160028a6e803f010c53d400b94f607940218048800b007c005800514f229ec4408021112a29c4051809c800b1a1400f8005053229ec28382d100722b0c5384039898e0b143e089c0800b324464986d513ba02ec000800b003e29ec00282f300a200e42838a79008a29c453d888905e6016440689a0800b007c00280390176002c45f800113ba324c64886d500a2141c022405194f2048403e8a7b1102094c050820b14e201e404188650132040c28b4005803e002c4ee8c9319221b5400280c514e100164ee801f1926324436a829702421a14002800b077e0ed439e800104a60d2c14787bf013601cc10580510242082c53d80530a910146028805500a629ea02ac5070589014e0418a71013218aa028c0a90166092a002c12100aa29ec342873d0016203c14b80390002094c4ee8c9106960014005801f13ba324c64886d5018a29c2002c28f0f7e026c328820b08e201e42838549000a014c02884c914f20b1433780a908ae02cc33488d2818b29ec08c8a790192066200fc03914f6002c09080bb0002094c05380f3018a29c453d8119024229e44448253014e03cc27182990b9a1f04263801f004202740518894818b03141798297080a03f43df80ca818b29ec000812116de29cc17580908073015453d800100160b2c35986ad08fa29c408c80c512ce264c17980fb09360a6434284e7007229ec06286850d660bcc14c800114e2259c24d800b0d5a11f407d899302320b2c6488c930dbe277436a838713f6280407a826b02ae14fc3d2403994f2173401c8a7b023209fc140804f159226740ab403980720a0c3428c930d7a1f042638811003e0d3c01084be8073048453c85cd09ce324464986df070e12a420a8a13023a07e401c80d081eb17f40a387bb11522412062ca7b000229c408c800b0d5a1acc23e85a503ca00b204cca79081e013a02aca7b0002002c090825312ba031405383db01ea1acc356847d14e204640df813900aa139c2858505077e079404c839081eb29e400580bb136629ec4ae89a111fa203445f891d14e1031653d895d0016265c538400b801629e2059c1ad0362115a054c1b3036e115a03eca7b03ca15fc021c11b14e1002e53d8001024201f4175809110f60484005873d14f6000403e82eb012203fc054874501360484005873d14f6000403e804305d6024407f8253041627746498c910daa103c174850b0a0a083c263874501660ecc1a2810310ca29c2059c2e907be29ec1e58651080e11c406240a98e7a0004430886514e10246129813b16cd01f60058a7b000201f435986ad096a29c408c812f005901f653980bb1372002c39e8a7b134214ac3fe807d123a29c203eca7b000222444af404380161cf453d80bb0002010c43d8891111e223436882dd0dee29ca021ca71001629ec08c812f0085002e0058a7080a712bc4dc8a0914e5011625789b9026629ca00fc507003e324405383db056221ac56b8a8f07a5002e0058a7b0002048412981370016010c53d81190002048412985cf00a6002c02185cf14f60464090800104a627746498c910daa076c1a5887b081e11644b682c9080e011434284c700fa29ec43d89e102c901f60a188610a1614140818341075e0eec3e0807d0136194408f820b00f203d4048407d82421a1412989dd192632440ed801f0696057c04d8651041601e410b8161043e02cc27440538196029c1ed84e311220dd41b980f30f8204541a7806d12f201340a98a730242101c4a684c7161a1cfc283889508b201f40fb80a911ca014c20d89290c09054e0fc863d15ae225209bc627013a04dc43d8891019504de168850708e2010c1fe806f000200b453d811913ba324c64886d5003e04dc0ac8507000a0b4453d8119017600046488c930dbe007c17f82e914e626e424489a109de0a1c34282c50f3e1f0456a89cd013601cc547858302a6217a0acc4c7161904de1fe806f14f618f431d88db0a5a0b2458d83db14e626e409b848915de21aa0a9c1f310c504de1fe89d0820706bc0da824881670884278404594f621ec550856f13f6054a021ca7b0232000412989dd1926324436a80b314f60464000812104a627746498c910daa007c203894904d6040c05384e301e60114021823d030a10143ad40438496142c28280430132217a059c0b30b9e04dc09080cb09c6224401c40b394f60464090800104a627746498c910daa007c135810302b2032c1ba8373076602ca0acc12104a62d5c0a480a709c609ac53d81190086282c42f850b0a0a026209bc87b0ae1032e05384e310be2d3c4aa850081332554289404389c622442028043026d01160908253014e03cc27183db04d6324c64881db12ae218409f850b0a0a061437c840502b500b635882cb027d002e53d800114e2046401685cf09c60114448800b129200e2005c121017629ec4488b590132257472a834b13ba29c453f8c7f19720c8c6668b3903c607840f2801f08a20004709800b1926324436a8d991bd205946ea840505d629cc6c08ad90d0e1a3c0658a0d152233e411d89aa808b00040168a7b013225a40f28a7109c6255c6498c9103b6) (q (ReplayFast.packedGroup 6 0x26cc2718047027626840ad82cb0d6601240058a6f0002029c271815b086e014a005c38d0716295c53c800b015e25541208a71123a1ccc1648b450766008a029c12104060154005404987b60002023ca71000200fc3fb87fd0236035c0238049086e014a023c001007e0f6c3fb87fd0192046c06b87370e2500fe5378a7300020bac0af4031806203244d9858914de00cc53781330062032400089b30b1200940f081e3030a22d420280fc806329bc0c480330d661ab4018800b01c229e2018ca6f000200b2012c0010a222182011c4c70061007e0008023003e0412011c00104be029c00f803f029e138c1ed8b4f10be03a415880ef007605ec012820101ee02f45b0803b09c6053c000825f014e02b40d584a714de099454284c50b41007e011800114ae00ec3e8801f00ea0dcc0958a6f0065007e3e881e5003e0122011c00100761f44053807503c20f6c1b98025080a04ac01f81590046144459684fb007e011c129803b029e029c2718201017a015c15889f30716129c1cc827080af00fc1298b608047000401d83db0fa207842028a5714e2046c0978023008a000412980a7007e2d82023c2530076053c05384e3040202b410a81ab094e211a022c00714e1000e538805d00f629e423a811b019621c406884e7148e15fc39e808d110e015c3588003029a118c43e89e300c229cc2578139121a045c27a8655050e09dc3b68b330829000e538805d00f6000400183fd14f211d4523811b0196094c43884e70afe035439e808d008a109c488890d115203b4539804712360ba421785c50f8603e2022ca7100ba01ec000800307fa29e423a811b019621c4523804514f2291c538811b08ea01742bf80c5019621c402789d711421a62022ca6f098e01bc1358073020222b4086840b06b6246c1c1804508fe02642b08a7280f729e4523811b08ea15fc06280cb10e223dc0a286990b9a228407f407384d601bc2638101021a102c1ad8383161a0bfc3d9405d94e2015c001800700020174001805714e2000400383db0da20acc1da886b14de0ba42638585081601bc13580bb00f6042202eca730ff204e43e18a6f09c6029c12983db07fa01bc02e80eb0206124a02ec40b01a6058a02bca6f00060004538847501260334060840b1496166200dc0a700e6015c04a40198ff2031a001ca79000611d4538400389c60554538805d0d62291c402800104a624e40aa8905084e29c4001817f0032052400d8a4702aa29c405580d5100a000408d808504a624e44828427122e09d422280e308162b5c32b8ac9080a173414b8058803729cc00d8a4d120e221c0418b950eda044a00cc805148e0004538815502fe00ec04282531272241421380b9148e05545388805000205fc042825312722414213801b0032293445980ec817329cc48b8445011f138c3ec80e30f6a030a042c6b1100a24e45238155120a0004129803b14e2053423182a302aa24e44028a470006017408d898102fe138c141806110fa278c53984af088a1b5c047885308320a342e3866b14de1e0c264818b09a9006e52388050002094c00c893902aa241421380b90da20acc05384e306e60ef443586b1003604dc0af8041065221d40748481021e28ba00dc87901c628dc3a280850292043c4594019800202fc1ef801d003600642a780a6817f094c00040a38f2202fa04ac0a30719005600a8094827b046c09e400998fe002208ac03b0229058608d859a828b046c0a2415f80760242076c0ed14d503ae0758a6a82b7094c000415984a603a202ecb2d00b9001e000800714f5055e01d80f282a70f7c053846881f71fbc4dc80fa829731fc0908b5e807700ec000414780760002029c05314f5010e0218a7a80ab015453d4127824e29ea091c12314f505162b28a7a8237046c53d4107820e29ea0a1c27914f500ce0198a7a809f013c53d404b809629ea08ec11d14f504ee5148a7a8273051453d413796ba29ea09acb7114f504ce2ed8a7a823f2dbc53d4119928229ea08bc98514f5040e34e8a7a81ff25b453d40fb89de29ea07cc81514f503d62958a7a81c312d453d40d7893629ea06ac96714f503465008a7a8197220453d40c992ba29ea062c96914f5030e27188b6818309cc3c383fd00de16ea05dc6eb003200742bd40b393721552054c3050ad5028e0578134810716f40414087810e1d6404381e50a1a21845374087810e29c408d8a7a813f101407e4087810e240c47f86010c06026632c8a7a810f2764537408381c221f40a5405d94f6257405540538086029c1298121112201740418b4f10be2d5c2718051056208dc10082fd00be29c404380530525020e4448a7880bb157c53c4055800222440218a79111223241ed80a704a60154090808303c2078c11b84e30e261f04100839101aa021c149805d00a1020e129812116ad01565388a7911120004029c0070a1a2322028c25301fa045a021c87b14f100e60028b4705b22d246354009864629cc3e98b39013e0c1c3e6800917c900165378a7914f60004002851114822184538811903ca2c9c01c8a731372094c1ed8a21008621ec31788ab115e190c2ad4043800a29ec51f800107b6029c2888a4110c207842418c931922076c4ab82530486010c0d681b1116a1e6c20280c301821d6c1c6899109c2035a01cc001000a144453d8a410072) (ReplayFast.packedGroup 6 0x441298a710062042c019816d0486049453c8643116a2d6444e800f009e0272001c00114de094c001824314de003445a80050331000e537826b006e0014037800d00062cb4358800f09920ff43e088b5161a01c2007c01706e604c2006c001001a004c0078003154d003e000848314dd00260008b2f000600242418a6e8013003c0f084e30011003e0008005165e000c1298241001e0104015802907fa0f7c23c812907e5003e000803b04a622141b9828f02922d5a004c001000a10c41fe888506e60a3c00489e6800b0014537400980020f7c12980a10252010408a4005800229c400580110032144400a8a73023626e400d86b3005a07941038099000a2f944cd889d00710016000804300321444005801b005a01f406a8a71023600440f28207002a3604539814b007632e466680090d0e008467c8a91114e31fc08389b908c2262472a85e1000a003c29784430162256c012884f0fca1a541be803f004629e46f480270c1e0e04024807f00ee0b02012c0010032144400d86b314e2046c008802d03ca0264103801514e61fbc0058b01004900e60088a71023600961068a78801f03443598a710236004404c88870d5a3604539814b007632e466680090d0e2a4445381070f2231fc4dc8461131239543f78005023217240248e1300722c0423f8e010d8231ac00784a5019e009450e8deb0b56057403f87e512f61a54022403994e2046c428885308ca19ac146895104f9006e00a8a73008603ec00d4021802a29cc02187ef0272006a00cc0190086005453987ef0272006e0088a7102450066000826b002a360453980430016004401d8cb904a629c408d8ccd19f2091425e81e510e226e44bf8c7f0296002472a803909a62a443c888a70036000400a8a73001609ac129824503ca26e4010890d000229cc1298a7102360064023401b9c26003c0248741003616ac06c802712f501260008a7304a62dfc4578046801f29cc4dc8ccd14e227e400783070f9a2b92023ca2109b100de000825303c20604125401594f200045b583df14e2002c008825302361a14053840502a6022c46e854f159211c400a8745006d010e537800b016e2762005c00b0086000c4ec8a6e8087002c072800b05f50046008804300150046000850d14ae011c054801114de00044db404782aa29e2008c0010022005c181879a806b02cc53940038002000c0438034808b0df4052808101ba016a01fccb9028202240324027804e29e2007c1211972003a01ac003024e29c2019c04d0ad2039a018c031013a29ba018c00b14f2259401d8b2d0d620a745388475023602ac443853103aa00c4062813504361d943a1874708220c5a018ca710f0e012a013c60f0fbd00963a084f280470504033401f8142026c2d98292803701a448a84f28033225c457846a801f31ac1b684a50145002e005800714e1002e000800b14e60fac159886b014e0ba4024400b80020094005825314de051c27180a707b60064538800f018a0004012800b028e00c4053804704a629bc3fc89b909c6006c48b801f04a6029c0798297012210141b582b7169d007e58589310532241401187c1022a0e9c06d894b14f1006e003800100160f6c27180a70b32006c0278ad70815006e005800114f205542cc83db028e029c023825314de138c31383fd00de11c400d87c1007d00660a1811f0d5a1acc538811b027a05842d283bf0a52079436880190129003e06a80c50002002c0a383db014e011c1298a6f09c623fc55485fd0b32189c1fe806f14e211c400d87c1007d002e00f800100161b445a782b7014e138c1ed8031001e29bc090825300a21efc0a8809514e626e4016895f124a187c113400f8002002c006800f1681002e0188001014e0dd4023800b1b020d3c537400b803e31ac16c8033007632e416b836919f2134c005802500020f6c05384e30062295c53c837504a6045402387c114e23334003811b000a37a47098e551baa009c1658a6f18fe017c263806d168e11443e987911522229c06780b113f22af452c8bfb15ae0b142e783fd15920d02013c01f18d60b64019803b19720b5c1b48cf909a6002c0128001014e138c0188a5714f20dd41298115008e1f040228a71199a001c08d81d113720a5c6f48e131caa375407a80d7006a247402c873d0b9a009c02a805303b21b1456c8b1302a2015c6cc805d18d60b6401d8cb905ae29bc54881851672017c43980c280bb2d2c08840278002094c01d83db0016007c10181510d8a1b2414281f100a6037c3bf80270f0209241f7827309520a043354057824611ea02ac01f18d60b6465c82d706d2134c00080a707b6384c012800b1caa37545f287d9011e0db4078845103ce1f4c6718a9113f202d2029c60b0c35011600080a707b629cc159886b008a0122019c00107b600cc53982b310d60ba40538a71000e0126539800107b6057c43a8041145e0562019c001014e00cc023c25302ad00fe2718001014e046c00380d3081611e456b8ac8806700c41ba828f0f820004129803b09c6029c1ed8025003e0ff450a806b047602bc101815108661664069840b08f20b141a684ce806300041b980fc804b29bc0008b2d0a22120c01980238002094c0538157030a027c45a400b94de002c2888b2d004200940f181e1012d002e01f8031000229bc09080a70192))) (q (ReplayFast.packedGroup 3 0x29e40cc84711372131c129811b027e00b40c288b501ea002414c809b00b204940968561006a1e2c03182c90a46227a007c001003a29cc2638685058a26e4586834305fe0d7401e847f009a0004129801f075e037a006c00d14de00141fe82e90ff500360008a6f05d60026000810b007602840028a6f00de09ac12983fd021201e410581990f7d000e001826b14dd000e021801300620014006800914e6000c3fc800f05fe0ff453789d1116a00dc162807080270004001800914e61fe4006800f002609ac537401389f6222c0c28a6e8007002453989b90002004c05080028027000c0008a6f001a002453980430016) (q (ReplayFast.packedGroup 2 0x29bc538800b0022000c2888685000a00341fe806f001e102c27f826b021229e40cc8471098e046c0f281e300fa2d643df87c101aa0a5c4e0805905920474291863511422462004c00908ea08f401880c10526177c01740098002002c537804314e200440018511000a003453983fd00de003c205826b0212) (ReplayFast.packedGroup 1 0x29bc0008a71000627640034003812600060008a710236002c0218005000629bc135806f001a0ff400784c70816042423880090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000000600000000000000400a0086080000860000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000000600000000000000400a0086080000860000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000000600000000000000400a0086080000860000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 54, 59, 79, 85, 86, 91, 101, 103, 114, 173, 174, 230, 235] 0x840000000000000600000000000000400a0086080000860000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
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
    exact (j9.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
