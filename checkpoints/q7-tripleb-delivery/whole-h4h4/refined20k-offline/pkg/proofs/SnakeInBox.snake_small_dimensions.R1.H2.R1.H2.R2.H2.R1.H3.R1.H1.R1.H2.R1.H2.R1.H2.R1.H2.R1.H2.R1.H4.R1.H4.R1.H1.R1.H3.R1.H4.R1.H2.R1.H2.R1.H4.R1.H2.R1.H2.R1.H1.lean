import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xb615429813) (leaf 0xb5563234))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e43b839) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021842e851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21642b849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac3384f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15229c52889) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea35469855)) (.fork (leaf 0xf21a433829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1742d855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa25449815) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23746689d)) (.fork (leaf 0x1e61ec39853) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17e2dc4f897)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1aa1d42a853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635469893)) (.fork (leaf 0x10a163) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x11218f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c434831) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2ac5288d) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee15c29847) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d632c5586b)) (.fork (leaf 0x19226444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda13425845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629c51883) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba3346284d)) (.fork (leaf 0xc217c2781f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722844c889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3ac668cb)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe615c29813) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1ec3983b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ae354698c3)) (.fork (leaf 0xd619c31823) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7e881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e324638c3)) (.fork (leaf 0xc21642a849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2444788b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xee1642b847) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3b4758cb)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0xba1542681d) (leaf 0x128820))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xea1642a815) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee39c53867)) (.fork (leaf 0x104a07) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e334658c3)) (.fork (leaf 0xf616c2581b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a625c49883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e440879)) (.fork (leaf 0x17a2b45288d) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a631c61883)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b42682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de33c6584f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023846e8d9)) (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb155b2b4)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45b899)) (.fork (leaf 0xe616c2b853) (leaf 0x11b806))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x10218428821) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4b88f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354668c5)) (.fork (leaf 0x1b21642b849) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0xb215c29817) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61b435863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xc21742a84d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1aa1742c855) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1de39c63867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19231c62889)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x12681c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a224447889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1d439863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x20238440861)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045e8a1)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19623445883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39867) (leaf 0x138840))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45a839)) (.fork (leaf 0xea1742a853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f470881)) (.fork (leaf 0x13e25c4781f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21642a819) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e23c4580f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c43786d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13224444809) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x14e29451883) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3346588d)) (.fork (leaf 0xc217c2d857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1aa1d42a845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43d83d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba35469855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e821) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61dc39863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ba3344e88d)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xb215c2a849) (leaf 0x123816))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15a2744688b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3582f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de33c6384f)) (.fork (leaf 0x10aa13) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10210418821) (leaf 0x112a23)) (.fork (leaf 0x1ba2744681d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee19c2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb355f2bc)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe615429813) (leaf 0xb6565234))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e434859) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021842c851) (leaf 0x12b826))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b21842c857) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f821) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1da394568a5)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xea1742c855) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x10d1c7)) (.fork (leaf 0x1b617c2d84b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2b45582d) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21b43584d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3746684d)) (.fork (leaf 0xfe17c2d857) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac678cb)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0xe616c29843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ae35469893)) (.fork (leaf 0xe619c31823) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xf21642a849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b45588b) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ae1642b847) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x18624c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1742a81d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1aa1642a815) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43d875) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1b616c2581b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13a2644a893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc4087f)) (leaf 0x1da2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2444688b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b42682d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe17c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb255d2b8)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1a616c2b853) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e234467851)) (.fork (leaf 0xe61ac33863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17e2844f88f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10e1c5)) (.fork (leaf 0x1b21e42c857) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x10e18d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45689d)) (.fork (leaf 0xbe1642b817) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba35462855)) (.fork (leaf 0x1d61ec3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744c821) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d636c658c3)) (.fork (leaf 0xc21742681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da3ac568ab)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xb215422815) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee39c638a7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c31847) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d232462889)) (.fork (leaf 0x1b61ec2d853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16625449883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61d439863) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631461883)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19623c45883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac2682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2f45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec598ab)) (.fork (leaf 0xea15429845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635469853)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c470881)) (.fork (leaf 0x17e27c4781f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1b617c2e85b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x10d18f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee17c2b853) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61ac2582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13a2540e815)) (.fork (leaf 0x16629451883) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1da374688cd)) (.fork (leaf 0xc217c2b84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ea1d439835) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee39c6b8c7)) (leaf 0x1722d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43683d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21a433829) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4c821) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d636c668cb)) (.fork (leaf 0xc21742d84d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc31853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d44e895)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xb215c2a819) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc3382f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x620bc1682b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021842f851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc5a899)) (.fork (leaf 0xe615429843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021e43a859) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021842e821) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca31461845)) (.fork (leaf 0xc21642b819) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xde1b435863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12222408809)) (.fork (leaf 0x14227c48821) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xba16c2a81d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61cc31853) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be35c4f897)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1aa15429815) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1a433863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x85)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1b61742d81b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12223c46889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c428831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbe16c2b853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xae14c23817) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1922a444809) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xbe15c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19a3144684d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21dc39857) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1be36c678cb)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d454839)) (.fork (leaf 0x1a61cc2b853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619c31843) (leaf 0x12c828))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023fc78881)) (.fork (leaf 0x1be2844f81f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae324638c3)) (.fork (leaf 0xc21642a819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19e2444788b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbe15c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xb215c23817) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3b47586b)) (.fork (leaf 0x14624c41803) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227448821) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba334658c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1aa1d42c855) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61dc39863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2f45688d) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a632c61883)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2444688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x107607262))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0xee1cc2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45b839)) (.fork (leaf 0xb615c29813) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c234467851)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2844f897) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xf21642b819) (leaf 0x124898))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822f45a89d)) (.fork (leaf 0xee17c2c857) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c861) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ba35462895)) (.fork (leaf 0xf61b43582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0xc21742a81d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x111195) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x10e1dd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17a2ec568ab)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xea1642a845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de39c53867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5d03a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a232462889)) (.fork (leaf 0x1b617c2d81b) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224446889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2b45582d) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15623c45883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xbe16c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be36c6b8d3)) (leaf 0x17a2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2f45d83b)) (.fork (leaf 0xba15429815) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635469893)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f460881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae33c638c3)) (.fork (leaf 0xbe1742d81b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c437851) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ae1642b817) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac658ab)) (.fork (leaf 0x15224444809) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c69857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba1540e815)) (.fork (leaf 0x15629451883) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da3346584d)) (.fork (leaf 0xc217c2d84f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc2a835) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de39c678c7)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43a86d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21a433849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f899) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d6334658c3)) (.fork (leaf 0xc21742d855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2744a893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61dc39853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1be33c4f88f)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21642b855) (leaf 0x123896))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2744688b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021842f859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11a804)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a839)) (.fork (leaf 0xb615c29843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e434839) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021842c821) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21642b849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3783f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1b235462895)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613425843) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f821) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d636c678cb)) (.fork (leaf 0xba16c2681d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3945a8a5)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba1642a815) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1a433827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1101c7)) (.fork (leaf 0xf617c2d81b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61dc3a873) (leaf 0x110619430))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2b45588d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15623445883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c63857)) (.fork (leaf 0xe21b43582d) (leaf 0x131832))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xbe16c2b81f) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc2b837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ba36c6a8d3)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d44c839)) (.fork (leaf 0xe616c29813) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1b21642a849) (leaf 0x12589a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x108a0f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde14427847) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee1642b817) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x18628c41803) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e821) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1742681d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da394668c5)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822f45d8ad)) (.fork (leaf 0xea1742a815) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235469855)) (.fork (leaf 0x1ce19c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e3346588b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2644a893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc31853) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x17a2b44e88d)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a324628c3)) (.fork (leaf 0xc21642b855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3584f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1be17c2781f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2744681d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45a899)) (.fork (leaf 0xe615c29843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x10f1c5)) (.fork (leaf 0x1b21642b819) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10f18d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be3746d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1762b45588b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ae17c2c857) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3746a895)) (.fork (leaf 0xde1ac3184b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e891) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1742a84d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2644b893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2ec5a8b3)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1aa1642a845) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee39c63867)) (.fork (leaf 0x10317b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b616c2981b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e634c59873)) (.fork (leaf 0x16625c49883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19631c61883)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1962ac45883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be33c6584f)) (.fork (leaf 0xbe15c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023846f8a1)) (.fork (leaf 0xee1cc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb0d5a2b2)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1aa15429845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x107163) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x20238460881)) (.fork (leaf 0x1be27c4781f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b61742d84b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x11018f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c436851) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb215c2a853)) (.fork (leaf 0x17a2b4558a5) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe15c29817) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be35c698c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1541a815)) (.fork (leaf 0x15629c51883) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ba3346288d)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644b889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d42a835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba36c668cb)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea35469895)) (.fork (leaf 0xf21a433849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0xba16c2a84d) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba3544e895)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b21642b855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b899)) (.fork (leaf 0xe21bc2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1101a7) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021842e859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa611421803) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021e43b875) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4d62234)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dac3b145259eb60c047ae45219d6a11fc75b44df90862cac16e84de8a3b0fdc2e4451187ee172a285ce8b1d390bfe77882ff1de514267be850889ff13fc7c3450989fe3e12283ca41147e2ce2282c5db0b95140e2ed85ca8a0316240fb44ff9f020c0c7c144fd9376278c45e89a089f71bf459444f98f22299a27bc9df1341137e5958857055509ce6cf82731b410a8e1518b2a89b30f1c5ca83c289ab0c0c30544c196560b9415544bd85562caa25dc5c9165912c61a2833f0585129e0b8858303e50d261a88348894b0bdc3b4878d0ec5127e23e847905a9126e3808b2888c327344ec8b3888bf25c422f4417936626ac59c4415882a105c161445f92ea0bc222ec70516510d261a482c288b7048409182d488b317cc050825688af2e243f94455910e290c504444992222454167443b8822103c16144399652134421bc08101fd023659484d1011a03fa219c40508060b0a1c0c90f070110c627584f70857243c4d14429879a0f4c16a44259f463eca1b8c3711c05108e1b88e0088430dc46ff441d86e237f220dc3711bf50c961928d1e88330c9468e4413864a346a206c3251a310ff61928d16866b0cd468843ef866a343a1f6c3351a190fae19a8d0a87d30cd46844337866e33ca1f2c33719e10f8619b8cee87bf0cdc67643dd866e33aa1edc00b19c50d7e1af8c9287af0d7c64843bd86be323a1dcc35f19190cce1998c7286730ce463143b18672318219dc33b18a90cbe19d8c5286573114195832f186d0ebe1958c32874b2c9c34d439996461a221c2c99f17c6268a1c1c8a114650e064eb899c86ff102c161437d8e7e1d0459c437b85ea1afc48d86b286e738541948e1686e337dc0008df8869f31ac0478c6c866f339c17b8ce8866b34140b98d06866333d45bb8cf6865b34840d28d22864b344c17e8d14860f334c6688ca916e232aa085c10b197d002e64b800b06ba0d7c66683071906324c651800b06be0ccc6668307199e32dc65c8ca91956327c648837119010c1e65f8c7916ca31ea005c37306f60d7c64a835d190e0d3c63b833918d20cdc192832d06620cd4183800b1f623ebc5fc400b8016301a183c30718290cd619a8c1e86630cc4616432d865a30f2192c32518990cde19b8c5a86f7325c653437386be0d741998cbb197a32a46558c971946324c642837198e631ac5ae8c6c86570cac61082f318450cae1958c2486bf322417c8c8a86bb0ccc1a78c7486670d741af8333065e0cac6238c49188230d461b8c31184a079c611435f8676315a1aec33918c90d3e1a7833b066e31621a7c33918cd0cee627800318a10ce662e82f518bd0cde192833318950c96196832518750cb6198832d18550cc619a833118390cd619a83371f5e3eb45fb43378016301219ac30718250cce192832f18710c96196832518510cb6198832d18350cc619883331f5a3eac5fa43338016300a198c30718210cbe192832b184d0c96196832518310cb6196832f1f563ea45f9432f80163002196c307181d0cae1928c1706560cb47d38fa517dd0cb60058bfc86570c1c6054325864a0cac7d48fa717e10cae0058bfe864b3034183cb251811002e5908bfa801300245da800a860b00245d9800a860700245d8800a860300245d7800a85ff00245d4800a800f00245c7800a800b00145a4800685fb00145a3800685f300145a28006800700145a18006800300045a0800285ef000459f800285eb000459e800285e7000459d800285e32c9c5918b3485ab2c945908b32859f2c8c5938b3085872c845928b2e8573002c58f8008855f002c58e8008853b002c58d80088533002c58c8008852f2c3400542939616002a148cb0300150a3e4f9800a851b22b4003428b90d2002a144c781000d09463af8002849b1d74001424b8eb6000a124c6df000d09163588002846b1aac00342338d4a001a113c6a3000d089633580028447199c00141e78cca000a0f1c0070cc600120dcc0070cc200120d7c0070cbe00120d6c0070cba00120d5c0070cb600120d4c0070cb200120cac0030cae00020c2c0030caa00020c1c0030ca600020c0c0030ca200020bfc0030c9e00020bec0030c9a00020bdc0090c96002a0bcc645001105de320800882eb18f4004416f8c6e00220a9c609001105463038008829f1814004414d8c0200220a5c59f001105262cd8008828f166400441358a0e0022099c505001104b627f800882570cec002412786720012092c3370009045e19a8004822b0ccc0024111865e0012087c32d000903e6195800481eb0c1400040f386060002072c3010001038617e800081bf0bdc00440dd85ea002205cc183000902de0bf8004816b05f400240b382f20012058c177000902be0ba8004815b054400040ab829e0002054c14d0001029e05c800480eb02dc0024073816a0012038c0b3000901be058800480d702bc0024069815a0012033c0ab00090196054800480c7029c002406180ea000202fc07300010176037800080b701ac002405980d2001201fc063000900ae03080048053017c002402780ba0012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x181e6608425993232b20d9cc3103650f5e61781b286bf10941af83d71f310d7e1af8fa0884b109430383d71f2d181e1af8f9e8a4b14947ac86071e9d14962928f628bff17fc7ab86071e9917fe2928f608847108c7aa86071e95108e2928f5e884310843048eee88430bfc77d441d883a1824776441d85fe3be2209c4130c123ba2209c2ff1de91036206841306e63882209c6131c5d10363058e3c87db0fb420683731c3d10363098e2c87db182c71d43eb87d60fb41b98e1c87db184c71543eb8c1638e21efc3df07d60dcc70d43eb8c2638a21efc60b1c6d0dc61b883df0c7a379a1efc6151be90ee621183b90c7a37921dcc6151be50ec621083b10c7a378a1d8c6151be10ebe20e83af0c7a37821d7c6151bdd0d3e1a78413067633f41f6434f865a34a2197c32f081a0fac1ef8cfa865f0cb469341b3877217fc1a783b1065e0ebc30b41b1836206cc05c858c8d830bd404e807682ab0bdc0cf816b02a91ae600088c3113a21d2359c2f50d721aca358c2f50d821aca2e8c2f500fe01da2d4c2f5017a027403b45a584ce05742d485a08b0b0bcc2e8452985ee14a22bdc2f500ed15be0b285848ad328fc520856f0ad114ee17a808107f201da1ecc2f50d650aae59582b705550c062bd83010a760f642d245fb819e0bd404f83f90bf51abe3e3837a8d5b11cc5b1846c8d572ca437f8bbf08b90a9e595853d17020a9a2e6c1d716ea07622e4cb2d0b9a2e9c2e446a98b922cb205dc2f901751a9e2e68b2c8b8b171459646a5800e21aa351c00110e91a861818afc8c7f00144574305860a18fa081c10316511a6e37e8b288d331bfc594469390622caa346c82d16551a2e17c86e28d1305cc593877c86130004184468585ee055233ec2fd0f1119ee17a807681fb03f45944107820e2ca207fc0ff165104060808b28820b0414594467385e600b219ec0050679061e17e818680db000c036467185ee1d8a17dc00705f519be1828b048013002458745c78b8e2cb2336c2a716550aa61548b2a8cd70aac595466985ea1aca324c82f165514fe4158b2a87c3002432443bd8a7614fc59b433b87c20ef466d8cdd19a63344183833b077a336c668873919a50cee5948129197e330c6578c9706750ef61de86690cd60ef464b833b196232641dc85ff069e0ec41978617075e30bc5a78c308cd70ef46558caf192e0cea334cca9195e325c19d454f9d6a153c75b466788de127c23d84770422084c59b4665936a0e12331c35506b60b0a330c0d501a20b0a32fcb29107a1b1c24d465d833e05ac0f9465b933a2f7c4d1465982ca08040fe4657877e0f0c18c805905a919565338be114c5185e30b8c428c0b18147bb46538c0a3dd21dec3bd19910d3e1a78c6e8bff17fc63e4651951a299a327c0a305d6095a326cf51152a3d4a325ce6707aa39a2323c2f5080217ea322cd9f100e3682321ceb512ee3ada320c389022a0e2a31ecddd05c6376a31dcdad1b5e367c6d08d931716362a31ccb2901fe2da407e463787222d341c6463594ee1772318c49f0c5f0fcc25f84448c57035c31482ac882f105c4d146239652041c5a681028c43099412f41999656066415a82a88c3f16240c7856287b71e343ca82ce85c721941718b2a86bb1b7439143378f2e1e64167433585e619c2199c91b122e0b3a198c47b08ee2cda192c9a117ce2672005c3310c3e0c9419a83391a060cdc0058c970666327c1ed83071965002e1ed830706ba32dc665800b19c9187e1968d2c866334fc69e861f066234ba30fc33919fe0fbc20c83e5865a34aa19cc3e50c3e0ef4665833906ba32e230fcce1077a331c65f8cdf19a62dcc66843bd867232d464b833b8656326a19cc32b06663282195c3bd0c3e188419c833b0c2e0caa310c34f18e1187e2ff8c7e8c2f310402b8c3e8c2b37a40038dea8c27388c0028e248c1738c44688e328c133b942788ee68c0f3d1c2ba8f488c0b3dcc2da8f7087af3e4c1828f9486bf3e6c0048f9c86bb0ccc652835f0bfe0d74641433387ae18141a783328c0b17fc640432d9a420cb4595879b1a45180e0b3820103f51806102804903ed17fe63c80a518f517ee04180768bef0fd418784448beb07cc05881f68bbb299c5f28a648ba319e433845cf82e602943fd825687e3282c5ec8a0c87cf0fc41f382d48b87097c12b809b05aa09d41378b368b8316042dfc09b05a916ee0b4858486ff101c1bf45b98b962cb2088c469022211ba2dbc1a50f262caa2dac5dd165916c639382490b5f1ccc17845ab8e062ca22d4cb5f0479168e0ae820103b51686133815d047d167e22d82d5007204222cec5df04d608ea148c8c511960b3a145c28f05160a4459c459b818a032416145998a32145c161459189e20f220a8c00502a6054419e42498e4e0924391458d88520e2a152c2a5055a2e34419458584ce097a2c0c25704ba02cc2bec26905a915de04580fe8adf1d3c3a88b388ad329145208a3f14860bc43a4874b1671159e7938a471e51159621483c68ac308e45ac823c8abf2cac172818b055509f66cf827d1b41157635e86fc8ab31eec3dc8b388aaf22e416745559ef217f47bd4551908620b22a7c98312fa0bc22a6cb7903f1152e6ac8d6a84db367c1368da08a8b277c4d4454397761cb22a0c4e1166d14f61528b2a8a5f07f45bd81f68a5728d45ed8a388a53) (ReplayFast.packedGroup 6 0x15da496c2dd02e207ea495c64b1ce124a627f86e70a122432492ca7d1005248627889df077d247e2c48595117a246653a8a6880170f5c46e800a87af33d40af8cf683670f5c02081b292273b6c2698ed8921b3e441af490b8dae19a2441c197006109161228722808f011c01786728abf2cac060855e8d5b13c44ed8472863b0c7423c86ac8253334c0948cd0894b0b3c3bd84a480a30144018c0310ce508ce39482330e451a0659487330d02220c5de869892131cd439b8b389107220c594490785e21a542d849058e621b4c3944045805e011433943d98dae0f62480c8a1147923ee59581a305ca0a8a47cc0530b1e05c40d081f291e70c841844079812a01e2478c6dd0ff923be0498078914f2cac16e88a690f321e435142159aa608546aa48ed9a82184a197ce9506573aa475e430786560c1c19748eb810e1e7a474c36d06de0752473ce7111cb391c72d48e18dae0b3a015c103005603fa46ecd5304123552247ceb5091e3ada46dcf0b1e3523666bb8d7e91af0ca423948d5827a0b52469ca7d14c9232609b82fa916f0d641a982c2900b025c05d47ff8ffe2012458c2cf113a28da457c45b023d22b66698cd1027605060a082d4900b201459c48ab9d5a3b0203cc0790cf522a670283131c0d229e0d182a2914b014c3dd432386460c22401c3db14c9125e24b82d48abf2cac15d855e8d17200c34548a385ce2cda448cd7f1b25223e59582a316fe19b233bc677066922363968bc30e4d220e34087330b5521f653a87e690ef1cc436a872890eb176c2e348738db219a2438cb290d8e213c34d42b396560acc16b866a90df193c4368173146521b62fc81710c9d21ae59487310d86126a3f3c7db0fcd21a6406846890cb031c06582c290af26bc4de850690ab2a3c5368a688d73220c35c48498ada00f41c4483184b62de412e482f8f9607ea0a2ca6f14d1050e0a28143166d20b659685f30a09208629f8bcb0d25207e16582b50d25206e13381650fa9206659485690fb619fc355480d814a028c391480989ce030c25c480785ba0ab23fdc0310aed1fe617180a50e451fde0ad816d0d09102e20580c70af51fd60ad81890d091fc613487ed8136096a3c5cb29107a1cc436189bb093514a63c585288fd32ca4362873109351f9e5078a0d110a1dc4178428d941a0a3450347e3935a26e428347df90fe1a8a3eec83b0f2220ca108c0cd0f35082e1058211093d1f6e5218a4505e11b3636686b28fb30b8c16e86928faf081401d85cc8fab097c5b382608a9b15340fb47d38f2229dc53547cd91021ae22bbcb29058e15da3e5c2db05da2cda3e4c0a50db211b23e1c30f06111eee01880cb031a19ca3dcc5db010610f2282c50516591ed617182dd0a7d1ece42d88350d251ec61008205093d1eb60c581910a7d0b4e15d82d30d251eae0b586848f4f145428982c28f47074c5be81d48f43056c0ee879f8402081416a479b85ba0aec0c582ac8af7028403f857a8c6b1e4431a4793858e056c0ea478f82ae0b523c4c033034e19ca3c3c89b0d451e160ad82368f07148476041079652041c5ad810088273bfc76e84128f033ae4765477f88363aaa3bece911d551dae7488ea48ed339b4741476386e6395a37cce431cad18567218e5c8c17185430546e59b4a36ea371cda51b811b863038d8e8dbf35ec6c746d19af636521fec3fd1ad50cb61968d4a8d9734cc6a5463d865a3512309cd331a89106e20d86e51d25106e1ef86e31d090f7e1d7863d1cdd0ebe1b986131cb10dce1b983af07be106c706437386e639121d7c6c9075e1b846e946c98d3e1b7c6de469f8c2e1b446d346178c0e1b2c6c846078c0e1b246be460787fa185c6b643fd87d20ff46ad43e9865a0fa46a3432d87ba0cb469a402d801e00341798051096200b203bc2f5018a020403b460596021dfa2cbcb010d3d147e57f888c884b165c28f432b86561be2197c32b19860cbc3038cd887bb0cac1ee84251989149629286048c13182430246f18a4a1bc23b0c6090de11d7e7928f368ebb3c8c79b475b9e4a3cd23accf231e691d5e7828f148eab3c1478947539daa10823a8ceb31d8d1d3e7588ec68e973acc76247499d623b123a0ce8b1d3d1cfe7318e788e5f399473c47259cca39ea38cc40d1c9d0dc66e383708e2737241b847099b3a36c2382cd9b1b611c0e6ce8db28e0335cc6c346fd9aea3622005c00b1ac91be666183dc86571be41958c9c8df33264658435f9f160d7a20ccf8906bd0fbe7c58f8e87cb3e247c743398672353a1a7c3391a99002e19c800b1aa10cee1a78d3686731be41f2841907de0cec19c8d008df30d3c69d46f3869e34e21afcf8d06bd13fe7bf84fe8c0b3dbc30246f19eda1812329cf6b0ca51b9e7b486528a4b3d1429246099e8614922ffcf3f0bfd108e79d842288433b8c210441d9dc2107217fcedf05fe182477542ff85fe3bda372ce810dc739ac31ece550c270dcc720440d9c2610321f6ce1107d90fae70783ea8c17382c1ef43738836182c3098e0906e63862309c6131c4d182e3058e3486e337641b843b99bae0ee21d8cdd5076118566e883ae88371b8420d86151b9e18f46ef46158c2a37b2370cdb90dbf368c368cd8d0d9735e4364cd690c2f355c1fecd4307d30cb469843dd99ae0cba196c607065a0ff41f48cf919aa0f72196c32d1a49))) (q (q (ReplayFast.packedGroup 6 0x84c24f458587b61612576c44316be1112575c5e106092ba6595853d16da0aa24aec85f0a7d200e53b88028e132b4c35047038e121c0c6cf8da11b2e2e2c6c5495992b225744ce4ae7919e2992570c2b7055925d6008801706fe0c7c2718468915313c418f846890d332fc64b8306905f11ec23b87b1105d1d5e2838b3915a628223aac5f310d10a96152868c8de71bcc3ab442188421d5a1f5c4210ea90ec61d883ea869f0d3c6b043398672358a3abc9750ead10364ba8f1085ff0bfc75c8ece87db0fb4454840d1ca125de1f68e4c883b0fb472542ff85fe25da06dced30839036606c80da95172254545480580422012028c0bf00a11fde42d87350e4d084631482108f671ecc59547898f8e1afc334450f83121fda1a8c3510f110d561aa850e894b06542524ab1809e2ac2201c51308052b7e493887285470a8c59548838192220a35bc7c10d6e1b3c334482190422caa3e6c9170f99222e1898b2311151b2e30586ca95bb26d44d14abb8f822aea425c5070ad2212c24d4ad9919e23341674ad5965a16642e348f38b320c22287c50f11e52b3e768841c959b014c3394acb8ae60c1206dc0db05852b263b68670958f290c44c8a34958b244444f8a8895872cb431485b895832b643374abf856e08ea55ec4a5059d2aee35f8a48957313ac25c4ab781b219ea252c18302fe1efc252442b936a10aa55ac0cf01a60b0a559c6f30ea92ac605f818d0061018e03180670475188e59480850c452abe46788cd12a12ab654987d295573af4554c9771d9a0bfa553c84315292a9601080190afa025c4184aa380e2029c11d406b80d601cc11d4aa18f22210c4a88832953f008400c857d013602ea4a8c7d10f9e0b3a49fc94d12a2281a486c021003e22b44af8b288ebf3c1c7858f210ebe1d8427f890d0a121b9c49f85fe953b231c4ef899c95372b543374a9796560b2c54ac64917a61a32547c8c713392a2e43d86a29513220435147819cce2e7473444138f02104a45fc8cd066d155e45f85568d4f2cb42e38ba50d4d2a0e3cb8a629503277c53fc9b5135129ee0ee8b5103b5297e52682cf119a26721c1ca930705297635d87c11491064e0c981970585040e0818b2894b31dcc53b8a0694af049c16a4a51846e01bc11e4a4f9b2636a2094cb29195604a213ec20503bd09ce13e8273166d201622d88048afb099c2be47fb965200f416380fc81972ca42618b2901961fea2e4cb2d0be21722526c923124e0b3a525c8cd1246267a524c9270db619a2201c403061e0cfc47942a385522dac1514a3d8fb628e2518c3c517260f0a341cb29109e1a0a517c2c30b3619ca341cb2913761a0c34c4a2d936a267a514c15b03bd289e6db82a11b69204e6cf88131b41289615d81d6843f0e345c8838a843b087410f8b369447027c33d4a21817a02fc1614a1f899a2cda50ec9751e1d286e05189fe943320fc541866e942720d42834a0586220b52501c08f047128065c8844093ff11bc5c9846c93fb11145ad843e91af227c46b49f789a6267a4fac0a308dd27ce41e86c70d3527c64d183850b2127be5048bc5141d27b64c487db0006122416a49eb807a07524f2c3430b19278e44f86a293ab097c5b0825a83f307e45a981fa93a7056c16382368fbf1344424414b91721f7a099c13302962cda4e5c2eb03e5272634982e303f9271e0af81d8908320ec42081d6938b1104222808304430c3c161410181fe01ac080421b9aa6355410d822105a9270627780a308d116be39885ae937f075405a81d6934f1c9c5e0872a932326ec4d0498f846e02dc11d498d86220e424c5c12b05a9260e46387528a77028429d4129860e0f740948cbe93030fdc489c5db08791d4e4ef899c893b134c278849d134d19360b3820103f10f5e17e82f086770f5c6a08d2f11ba0cec6a48d5c8c13193430446f392261d4a209cefd1226104a211c64d08450bfe48982fe8c170f5c37943739152182a0d9c3d7115206cc1b98e5c87d722a41f5469f87ae06cc34f8dc087db22a41f6471991521c621a7c3d7069d25f61eb833a865b06cc1eb832c86730f5c19c441b836622a41eb841b1d490ebe1eb88a903660eba3b1c1b307ae22a43b146e187ae06cc370461787ae06cc30b43df83660f5c45483df1d0518f60d983d70c791b261eb81b30d9125e60d983d70d3e36ea1fec3d703660ff21f4c3d703660fa21eec3d703660f72183c3d703660c1a303c3d70366181c6ca470180161c0237ec00b0df91dfe1eb88a903661dfa3b0c64d0ec1149632685248de3193437845ff8c9a17fa3abcefd0ead1d5677e8754883b244c20e442192263b5c21049779dfa3c024bacefd1e0500fe0ea803f03b525ce0ce81a1058525c60b8825e92df2cac1548b6f097925ae1368dac902f29b45398b389027205c40982f0820b0bc43ed8897146d040e0828b4b020525a6241811705a9122e0fa8b8303f90a1e6cf82871b41120e241848b166d25861e98039071d0d1e1a3834d0585172e59685f30b95112e225844d04ad257e669873919a10cbe7468521065d253e0af8773047d252e4408a1092932cac0d1894585ba0aa249fc5671e6119b659582df018219b249dc1b307ae35041fe4939936a267a49ac4d3098e2692499c3cf07a22cda498c9d7135124be214831b079119d63488675066915de594803d09a2) (ReplayFast.packedGroup 6 0xb6019802c819b102426380cd0971308616684d71681307e4d888bd1351307616787898db21e223b1c7630c961da260dc6f90ed130660668a9c90a321443374c17844e0bc260ac7bf0f820b3a077c4c7071103b607780ed071109ee6cf827b1b4130361488bf6912b206c2e04879912a21e2404c409098e20225fdcbfb18192c363e88b0c98272b8c59c4c1196561e443464c0f856a2a5a5ffcbc917fd269646389df134930365ff8906846b08d424d48e79ca638fc32588e6981726d434d478785221e1a586c6db16193026172862a86f30de42e6478791021e1a603c8810f0d301635e86d90cd1300e13d82d49803123c16a84899d6a122475b492b9ca6392472d892a93d327a40044877921e21da5ffc1ad037214aa483c905120d2ff60d6890697f706ac0d7852a87b31af41ec46cd8d9a1f6a5fcc15b05852ef64438bbc97ef220444e86a297770b2c42187f8950306e40d785af0e5a2eec482489795b2276c4d4452b8fb628ec29588970ef20bc21c1caf5070521d659683ff10e905a60b481869263231c54046ab8d5601045dc89310935010e2148397169d00be0178042946728cc1674b1d8f820f62339c0350ce60e841c646e78dce142258dc90f13b62b723afc2cb056a1a322aac5550ebd24ee6b38c9712751da658d87688367359c64b8b1d03651a7e64b8d670d3d1d0658d87408a172c6c285432d992e0cb220dcb1b192e359c58e841a8ec7325c6b387628dc3325c6b386e08c2f325c6b386168c7b325c31e46c9992e359c3644979992e359c4bc43fd992e359c1fe43e9992e0fa2183cc97060d152e6b3854a8c0f359c64b86068e03359c380400b9ace002c6b98d888eff2c6c6b38c97163a1dfa27fc55509fd14262aa850897eb2c6c7434bf39ace35c25f8cd671add2fbe58d8e8897db0b0410181da97670cdc53546878d0e2ecc1c8468793861a1c34d4877918e21da2a1c5430e5128ce3bd8a328087010c3394bb389a62eca5f4c9b5133d2f9601a802c9263134c1c440d5806a035243bc9b512610f7e4f38877120d0ebe6b38b1b192e0ebc3b486fd07bd24a62aa86f112511fe60ae8a7b017208f22ddc16904ce16ec3fc825a97c7057c5044be194ee1e445324bdf8aea075a4f5c57514ee27aa5eec9df17b7231c4d046778d2219da371c6e307612f662ba8a6497af2e5c1c34bd585aa10a4185838e97a729dc5334bd1816e1f525e6c85f0f7a1f7202cc07500b2295a5e5c4ed07c1058e0b181570d091bf63c08e528c77359c6b886fc841b366431d420b841608341984bb989362ee422e4bc58c521a324b5cd8b1b2e25aa5e1c03b07a6087a5e0c3f3165a18a44164bbf943a3c7a5deca43141d2ede372837280ef02841fc8076976b2cac16f8ab5111d2ece020869a88271dac2094b6788e22d9c2394bb1893e0fdc22347ed8be61fb25d7c31f077d2ea66cf82771b41293e6bb826d1afe293a081cb29010e13440814ba785ba2caa5d1c8c717292e861678a4d0d452e7e2f9864e973b325c65f895f07d10f762be82608253325c1ee8128968736046c98b428a2317cc2884b9b93622e66199899e972b277c4814b91883a397a45dc8bb11820b3a5c7c08f046d2e362f983f70bb612ec5d6850497170b0c5c4c0a108d12e0e53a8a0e97031f143e382ce850310a4140893287bb257c1ee4b7f908619225bdc6dd12d92dde0d188068ce31e5c3384b73946e2f7451c498582be281a1ebc489130a0f5a5b8c3270bf227021f3ce6707ce39a25b7c3b11b5236fa5b6c0b905a92dae1fb8b6496d311a45cf846a96cb127c18e846f01320b52038c43d00e211121d8cb1d07610dce58e837287732c741dc4713963a1c4a1b8cb1d06e10ebe58e83ae8ec72c743b143df963a0f7a272c3f308d211b4272833096c70b5424f831108852d864dd89a896bf1dc42d743d787ae0b5218bc31706112d765498a68816302c405781da81ab0354027867291d71114220831111d52d6e2e985d7161d0c162eb8304914f2cac31388a696b313c43568b4f14ad2d56129824f03e5017e02f825696a705c429c406180be01842344b4f88e601a42344b4d897e0fcc25c4b49856a201a5a3c83d10652d16208809f0ba125263218ea091b336b431d864511b1229e595894916d6229a5a1c26d1b512d062ec8304908b20dc4228b38967f01ac3114b3d810a042259dc2df04ba02cc12b4b3590d2184a599c26b04ca2cda598c8bd1362267a4eac26702d22752597c3c916aa0f12593c58f00aa0efa592c4d7143d2c8e3bd86708a8f16542a38a668703231c1c04b2184d2021455f45ab965216ac5db87e8963f028c2738468963b37341658dca86730ce46a08d48963739fc1fd8e7c96330c642398127078d1cf639e874305e12c5e04582c7046d10de36e8232825704ac092844283372ca41618865086d01460cd8050962b2ca4268803d0c712c4e5048bd714192c4602a84eb077d2c3e1038203166d2c3635e866896170b542be8089161301ac551806301752c1e5348bcd14c52c1669786cb11ba3572516c33314592bce57980089607217c3944b019d7a3afc3218ea10ed52bfe59582b70b3614f257ec23d14a202e42144afb80820cd257cc85d0e6a1cb257bc05503e51b1604582368b0b06042c245ab96521b1439885aa95df08f45af823e8427127c576420d841a)) (q (ReplayFast.packedGroup 6 0x4b40bb800f046215d42128b5702ee00f41638409098e138c3078b5103e20e5c1e7809503ba05740ad842902de287a212c1e90b2a299c534800f025a2d5c01e82c7117e0bd46298a1f02b6312a118c03d0f2617341c4838d0876135c2668397079a0e7404a416f818e01e204ac79f18522c3a007c64b1ca638fc09681e9012a36d4697897d067218ec5f98345156221a45828bf11b0a1c0c1b887190e7e2d5c3dd8c531d92004400788dd02ee00f41638d410c26152c6c0820d1b860ee420e8e5f1cea2fbc3a085f3094207741fb81d702de18b41188633084a146a118c5f304da3ce47b384bb0ca608c45fa8d7711ce1b445b74095807a0b1c3148611054215942ba85a30f2619cc21d809511a20e544fb8386812b19cc0bb838d072e0e7404a84288acb18a4308857f16ae05dc01e82c70b2a299c53488bf11a20bd462981f11106287c0ad826b03ca080c3cf87f50aca02142d68285048119ce1a28672943f07c4161843b18660c7c2d983c7169e1e7c214815d03b907a6595818b165604b40f482dd054515964998a1e83d32cac31481e9117a26c44cf41e9825a00f459582c70b2a062c2b288c7183229a4335857503d11596096803d165618a42ca8c5116ae04b4595818b1106159421d815b189515965ab8b2b031618a409682c70be60b743358c53094209ac0ae815b0b360c7c2b241e983d2075a2b2cb4f0ac9314e278839d1346134c5a84c4b858e29ec10085db18953146468839514d2267c2ba84d3070d287e50f8b508f831f04485421d9d6a3adc600848d090a0872627c96105a931361e6833c9897022c2688961176131263e883d8984f22d46134c4782d6193a11cc23916ea08ea622c57507e130d60ad826a985f152c6c04c25906204442be4c0d997e257c3034b838f2e303419b46df8a961b7a540c3f3149f127c2df43d79d6a3adc24783d68ca73c5c7838567186914263698a808847108c32985089313392472d43d793120f5a495c0a50e591b367388bf51d290e864958bf4843722245c1412d96520e84096866517d22cb44da89a304363b2478388bd0c96394c71f8d2f12fa0ce431d8bf3195204a45828bf11b0a1c0c6da83710e321cfc59486cd12d6370c1dc841d1cbe39d45f787411b16159c46688cf136a3c5c79c8f67186a2fd447383b11b7e293c41e865f17021c44349426b856a062c53d412f8fae0994135812f147315cc59b44a183d21282366c595147114961e3805908d5086e46884f116ae07c42f98595056a062c16e84a114f6057c0ae8a390b82062c00187d70aea299c1f888bf10521b320f8c319079a0f1a096cb29136a0e845968b2b056a062c16e82a9133e22f42f9893111a219ac4d184f1094229ec783815b1a5e25f419c863b17e632a40948b0517e236143818db706e238fc38c8e530c961cfc30888dd1d923c5c79c8567025a159c1d08b2d1e2e3d9c1fb8b29136a2cac15a818b05ba267c45e85f31262234433589a309e2128453d8f0702b634bc4be83390c762fcc6548129160a2fc46c287031b6e0dc471f87191ca6192c39f8b5704da23747648f390a4a152c6c0820d1b860ee420e8e5f1cea2fbc3a08c3517ea239c1d88dbf1b5232a4594895f1a8207f43038253197e22a455a412d9b1625ac6e183b9083a397c73a8bef0e8204b42078ab51ece2e7461a854b043504b6595818b056a0b742508a7b1e0e05742bf8b5716523ce40f88d410259086e5fa8b43043512865ab820503ca08046178263013610a425082d49473233c466895110be27844e883d9066e2b6453388330ef620e451c476982ba10a2292cca9025234bc6a0861284373104473412d9c7e34bc4be83390c762fcc6548129160a2fc46c287031b6e0dc438c8e530c961cfc4b58dc30772107472f8e7517de1d041368d8b16560ad43098ea1003200741e9821b16a2152c5a18dbf0762239c5fa8e9b1d5a1d443c18ab3159e1d6450e8f1f1e6217fc29284ff07de0d7c284865308463cb478d8f0b155230943b486f906e61b9461b82df1436028c574825d025a05dc5994c359d423a6c61a4c439d522aaa2dfc47308de0c642df4c419b7e0ec261fc2d508520cf261ec54b1b02364a03dc07b0cf5262e2398b4f131506d618f8468808706d40ae8043071930ee01d83d3071930e60518b3a986f32a45948cbf12be1b8261acead0ea21e0c5598acf0eb2287478f8f310bfe24a2617c2690afa10a4250c319078d0e862ca83a1117a24621d0cc35185e12b425084a909662cb430783a1096616540c88a630afe07ac0f788cd119e05dc2508a670aea0e441e7860f0be62ccc12f885f12a21eb21d0cb51029205dc1cb83a10f9502565a785b30bc630cc4998bed02b60b0c03d80950cf51f2e1e683cf0be62ccc5a7879f085205940ae8659030e053c3e54c35985e2cac15a84b703160b7425e4c2f985e2cb2619c31f061130c6241809508e1053e2f1814f08e530be20485f30bb616e20f8cc2f03e21fc416a8931163130be2e08931163130b62f185d50b712d061648b408947128c1c44c2b91ce2fd25a8c39116a20e3a51cca73102e141c5728a389853178c5a746c98d920dca604c2b51811309e5498918984b3a5c75485211d790b1616281d691ab1dec5644351809e02fc1a84777859e1a5c19a4137826e23523b2c7650eee19c2611c5970d1d) (ReplayFast.packedGroup 6 0xdce37283728943176c58b431580fe16a203ac0750b2a22f448c4309862a0c221a6c2cb05761a3203ac075165903561a680d48707020c36040958ef60e0a03ac4a1001e01d404a8381007a165427d88d114d215d4251834705ea220a27dc4a1001e02541c0859501de15d44638a68894706243c944a1801e025443b8b28873b034403dc09100f50a260c58b48829306340c482c281db25e41b94095829200f425184c701da01d42ba834116a225845c1800f058e1654534839d07aa0d04263803d0afe164c5338999032222fc04a88cf119a254414486db025a1ac431c885f04661f6c27d863e812b02542f984a1106229ec04d876889f71de45b944a3829200f427d88d1001e128c16389db1346134c4b08b51079a30c2302cac5066d0a26586828889f7165431d44a3807a01d4007878913b622fc4d184d3145d0a2645f8b308293164c2bf8b750b2a01d40a48a690aea003c5628a63066e2ca458686bd098a0d0461d8c05103a0a2435583d5012a1ccc39887db0c7e2dcc17e81730fda10a206ac18d01a90a263438b2882930a24251859316ea264c0a44289801e2dd45f2807514aa1e643cb859513262b6459486bd15be207424d84fb0fd21ccc02087db07322dcc34786050d120a241f84be5965201d4007859517ca2cc65988a6697cb2ca458688be908f211c41c850689472dd45948075107a1b1c0078993119a233c34d8b810082128c3c4833689472d2c5e284a30d1a062c3af880696eb003c58d8b289663233c4668b0d12a22b64591877b13f62dca590c8c714c52aee3de883286f3095c033825e86ef0ddc1bc46878d0e0e32501cda90dc51a7e5f28b42812b02542be4149969613141a08c3b097e176c5178b51008205241e783cd166630c41658b7514061a6a31fc45f0fb618fc17843b18d3e0ec24f9c9f31651222653a8889140d01d603a8b2b03160b7425a8b3080eb01d4595818b05ba12d659582b512dd128e25a84a2945f16545318b4b11a20e221cbc6dd15ea241439482330fb62dcc51d8779113216ba03acb2d184200f459582bb05ba062c007866b054603240628b1b13b60e044d1832509a623441c7896118a628bc1cb8b57079a30b42698abb15b2196417b842901121fec03280750be630a2517c39716ae00f415d818b0be6128453d815d02b610a4517843b164216b41844c318b4a176c5854c2d8be62252614c43b08e930860078b1b16512a3e11282ce94f3275c54742a996560ad415449c393b6307a429c9c314f2214a560c54b0da11b96370826d0dc9214e4298ac09097212c5944897936a225a5a5c5750a8d221e19f8c328c7f2264443863e86570cac06d41d983b62d2c0ec433b86762fc2582cb0517e12fd67398bf49833217c3194c0386520dfa066c62901992f964ea8da88727131c1c943af9a8223741d7453d8a7a11ca5c5c42916a12e26669813119a107a66698cd103d222b25c1c03d09ae15cc0764b41830628b254fc0d317c9288e17282ac92bb1ef44ae4a1f907a2f124fbc20500d927563228d8a91cf020451148d595b623260ee815f140d09de6cf8da104ee300a441cb83110518ee534899f0aea18ea082c1e3035a06e40824883918e298a434c8c714c520ae42f882a858b080c16247cb881a3c7a066c4e3068203323e0c7790e791efe3df88d48f7738fc729864b18351a5634a89a6846b08d434d47538bc612ea367cd4111ba185a35fcd2f0087350446e80428d6709b46d4448d936222f44cf44859d6a3adc242848d166d144e1f9833108e5036659585150a260362339c03703b90b6616c84bc8c430b6c31046539b860ee231dc4d301d918ce3de883d0d25003e2c7800e898b183c2628b408c5b1e9c2e440ef807a03ba2ddc9d50b75159619b8a668a7b2d3c02dc05b14ad14966ae8bf081db03b41c4437f86fe2e2a28ec3cd1319146e2ed851c81b3036429e442588222e221f1c09b04c50eb635f87c0801f003c59643959ce22fd21bec03d144907a617e873c81db0e541c3400f801e309c076412d8d9e1aca076c00f03d204b407688c7001d03b62ca8a690aea00f4531819101d908c61be87da81db1e4c5c182f501da0d1c3a940ed81de27dc1c4409587c62cca021c6130a95003e0078595117a2462018c067014e27fa007c5950062064404a80310322003c096803d058e1654533857518420e341ce859303de2df40c4818d03a610ec0ae80430852178c14088c9126500c6007812d007a16542c9857f006223441ca834514d215d43c985cd18420e1c21d8203099a2cdc6164031825a164c01882310ae603b420484c709c60eb45a840ed83d216540968593006208c42ba8a6714d222fc17a82c70ae62d5c01e8c5301da06ec62540ed83ba056c21d82c3063e0eb41e34031825a003c2bf8b570b2600f43dd803118a607c421285750b9a30841c480ed04061e7c0748483153d109609681e916ae1eec629857f0b2600f4163859514d2299c45f85f3094207740eb815d0ae610941cb83cf06ee10a45998085013620c42928c4901f910962688b50875b15fc5ab8593072e1f2a04ac8d114c5003e096803d0b2a003c0c88a6314ce23442ba84d10711003e0bb812d007a0b1c2ca857f001e109446883a7072a0eb453485750b461e4c2e687d7070e10ec258820309ae133459b8c31012a053c2438c3e884b)))) (q (q (ReplayFast.packedGroup 6 0x5cc0f944458b1e01545cb8b2680b701c402d844491e723cc16145a9810216a254cc85f15322dd2665c42904fe3326044823891a71e444694cc7924e29e2662ceaf0ea22acc3ac876106be1b9c2ff8f311e3e287456785211d81330e54988c7160d330615a85a4997b005c008843b0be611a22c8c4f10b222d5c1e344e789e2139c4d046c5856e176c3624cbb8bb6263a65cc87f13c5310659489bb0d0125b63038c4083f3099c4b640b385aa1e7c05981f897a702245e982388ebf134c24f843f088a0224502424b82be092c3af4cb788f20c643564c29858e1b125f6c7d718522fb265ac7d705a932ce0378bd294431ec447548a38cc6228a473c337187520be417849e8b8705942e1468994422ac447382c284e31a241388279166d20be0b2882e99632cac41a88590d2532be0c78589190532b6160823c908f211c51a4ca7858e15f4584815d0ac132961888bb099033204596465d8b12015432e4ca3859620f458a4ca18be6270264fc59500aa0efc5cbcb970781327659685ef0f4e1aa2619c30f096230ca64dc2cb05761a6a64ccb2909a2040264bc0891546111a5cccad91731325616184b1140325cc566443f940210fa5e9c0a714022f4a649c60b1a82352447e48d99afe25ac6cc88d8932322f44c84c9196521b1c4da849a97a7029c037843e8eef16dc5e9416985aa15f40b4469f85221dda303c1290c1635242928d810c0e1a7c2a54c8f9e6224a62ff8928991b29dc532425b82ca099c12d4c8b840a00dc46443b18c2e0ec2076cd8b01d932263de87ac990f00342198215810619ea107cd531aaa0854107464f82ca193a642c49f13f9320e102804d0a9919b659582b70cd92a6e594808b058e2c524d9c9b31535152e094860b1a921494309854b0d6635dc30b826d0dc532062f884ba98a7206c6378c5296c3155c5b04c7f813600c412e4c7d85ca18aa142c2e305092aee42f8aba880f014c1614353880e0d4a3bacb29058e1dd263dc0a118b531be1e68c6e85db29dc1764c798a161d2263bc57d12d931d62638415157109fe1e683d304fd1dbe42f876e98e7059416a4c71831e1e7c0ff48a380a20b0a410c90f18d11dbe3e8882085db1dbc52283f085af0bb45e5428385ae228a13fc28304fd31be18c83c88cbb0bac32e474599a61d14668466189c6015405182eb0cc2047a3e9cad90fa52c262be8b0905a92d4e2fc832716a5129e4218832834f069c1618053094d083e10782d498db01341e14c6b827204fc16a426f84de24ca1e5c2d5085201341e54c6993b6196a625c9db0d1a0c943e28ad8983b112460e41a7834e312a142c17303e50a0e142828305a925b60b2826291fb237429248f791fa23dc5e4445f8dba117c44c8af512d9319e56c89a898cb16d4503411581f204541e24b09810a2c22556c8c71559318e08b857c98c317ac59b4c5f827e01b2118ca3f148208c25e5c5eb1795317602b80550e45316e2f8817104ad31662f88b5292e317c44b84c5790762e043464c5581f204542c8461f8ada187a476c6cb11da20aa1aec85f06b92b8631380c115c12cbe07c8115165d314e62885c0882f274420b4c51809a0f4c5184c4b833e0b0a623c4e309712b860d182e515c12ece45a8a751765115e56d876d15921b1c41e817308ae097a61dc83d0d1930c66d483b89853057416a4c218aea29a229ec2010a793066094868719551d4e2ea8752979328ec5e48a369813202c3504c07922e246c434c33710d130163df8ad914c52ffe73a874097e72edc322895c97e315d45034ae9928224f44c24809840229ea1a9c35318650d2e1a5880887df2cac15a8ae886bf0fbc1af4bef907a20ca1cbc9e7072d275636b872287631b8c4ea83b097cb0ee41f64393807a0e4a5dccebd01b5288e0608a22896b2cac16e84b4975720e424d4ab981862ae25c6c9771cbd2e0e0528b6896eb27845794b5982960b3a5a4c66115711d7e3af823693eb17cc4fa4b45859e1db450340758b1201d220cc5f3188d0f961f2841896832ffc08244258be61092281c3f70a052b2e4ed83968e7b334c39e8cd090eb21d45d58aca8b8f2eac2e34b3186822ae2511c2bb0316288a58ec3070c252c5e73a88828b8b10242e2409d813a19ea565c3ff0a052516595818b1289135e2ec84d715952b160948b1b19551dd601e84c701fd1d9e2ed808b047519c63e787670eea19c254fc7bd168d17162f785c480eb163c03a42a983160aa2517c18b181100be01782c29327012c03646b39aee35fc36886b292f33abc760495d9aee185c1368bb68b93176c2e4428193b6268a13fc28104fe24ca3c3c7970f0e0cda488c40308720b0a475c4d111d51d960be8b408e271f143b243ed8e260fb21b8c37107d91c66389871889ff0dc438c43ef89fe0fba1f2c4ff07c91d065f7874091532fbc74d488397de3a621a7c34f17e50ce619c8bf2877337141dc482b9abe2fc240ec9db16b118e631c8b2c900b257459546338c662caa3f6c82b1655146e28d8b2c8dcb18cc59546c19222301a358cb8d165914462888b2c8b0b05f42c246ab93b622a2344c01f10091a1e60c8b2a875b246c1d644c58ae6131231fc6bb163900b605f802c8c772ee459440bd817a2d122a3c5750a8d14a63e7877b0a510e9602b83a4832f065c54f46398bb610cc35444fb806e048c102804900d9) (q (ReplayFast.packedGroup 6 0x2cb42f982a107ee176c2dc4c498f3e30d2622c9b5155f1b1c38344898bb609ac6ac875e87af123c24483d70f3e00ec53d81d702be311222bc7971a8a115a07acbe1155e03d25fec1ab17f9076e48d8c488163076c05887d48a973504697854a9b4700142d78d7a99cf082c6734da189de2f3a6cfc325136a233c19989a29b3b17cc6bd47e3917a1f8c4d04d9b8f6227fa6ccc7db179136565498c071261364654988c714d1363e3fb88168e770eb46a28ad889f322f448c429d94ee13e2118c29d0e7608c26c6cbc3149d362624f83111899361e189838c89db13b459b4d7d8aea27ac31b80ab01ca0b0a6bdc7270e56029467d4d79935e268a6bac8d10686298a3e1c31f0f8535ce0b2820116ad0f6648d83d89ae3290c6b841fb82d61eac0dd81fa9ae329144834bd7807a15d45eb4d6f809a08140ff402782e2009c4b88c5b00ce059a6b6c03b040a075a0edc0b70172076a50bc33714ee1dcc5f08a6715ce283456c8a1717022b224f7cbe313de283c2ba87a29ad715d42b68a6686430c845934d698f2220ca6b3ca45146935964da891515b22faa0b6c05502da358e2c781f297af2f5c6ab48f190be23c23fac16b0fe935865ec8ad8861b0c341844bd9970227ca2a4c54917b124be214858f18da24ba1e2c42906360f12135c023003e05743cf826a8b4715d453b85a29abf08141354d5d8b2a009a5c5c15d171532ce19b8b2095472a8c0448cb30175356e19b8d4c9ab315d453b87d69a470f346914d578aea00f41c44d518116176c6744d4f80ae16540f9490994c616540f94811941e2f1c505477195a6242233ec771102219f25f5c9a117d6267a2abc9bb0aad01965ab879f00ca01cc1304cdd862233726a6c8bd14ea29926a5c9db13e6297a6a3c42913d11b8e5268a788dc31b8413686e29a8b1e5c3df4d438f2e34fe3cc8a5e9a7b095c12f80670f3d01a65ab80690f3d34ee100805a977b1ba419a49e986222d42431caf110c62a444f44b5f95b62ef45af83f096eb2dd45644d35854234d269cc7310e662424569887c9a6f2ce456987e695ef165457b4d35965a176c2884b43961e29ea2a5c8dd0a951ace3598b43152a362a590ca93164134ce36b83369503138c5404cf1868233c2698c59516db2db43ea40f58f22129a012c0f5004a0b0a696c49f087d03a653e80e897a305945e8413b8276021c07e40b5841631ca057c0b5015e2d5a695c79f03ed2b7e1028ce693e71aec56f4223965226d441e89f315760eb41118797173109f601d827c9a530c7c2c84cd9918e336219ac8cf066933362ca8a931461154659587910aa128960438ccc806f0b543cf80371449288651081d6857f0afc1564d2782d62e7a60cc09b13fd204e60c86be84f709ec4094d259e3e1d6c6474d2386220e3a2abc557134134863d88b56978b279c1ae4ba987ee127c23a4a018c522cac41e8b81178909264ef82489027204c0018ba905a903a645e8d1e81c703a4071843c806703240198a0096af07ec5ab81fc91172cac3c88d1f119a233c4454d1796561ef468b4d1f8f22299268ec4f5179d0f6e1ed8d1b919a29a21edc3db14cd346636e89db10be1ca268bcb2b0f221fb212cc06500e6096268ac61d17952e9e2db8791174e12f2081cb290242040a65dc18b06f9059e5b6816705a919ee0458cba863b17bc1fb831c812301f4048867a962716d45894d13832216546414d11831a0bac0278658925f24bc16a4d0f80ca20c2686ca9314c5342e1f98cce9a132aa4683c5211d79231617182e511491b0646286c08b8f2cb42e385b881ef32ac07b8ca89a0b0ad41564cfd82e62e7a64fc5f906fd322602b864c98eb0bac02a81fe98c31aec31d4c3b8bc631825c3c5f30b7d011602282c2837306e40d7873c869f0d3c6a9833912fa34bc5c38d54873301041cc44578f8a115a610c8bf19f90ec642f8c88849b0ec42a5424b849a092a44bc34118e91a7e48788968c0f0cdc34f43fd87fa181a500c01114012eee41e8bba92db0ff44b647358e6a2ca25e7ca93193d2d4e2c78b528edf1dbc59547538ea62cb2586cc3b1655187e1a1861e953f15b461044d7859a135a43ac8751659140e2818b2c8b8b17145964a9590be2a7a2e4c5c9165922965e78b2a8b5310142d440798822031403c435b952a2caa1acc359114901461ad8050922b24545864789922a1e2224bc4971d69340e044843e9a03008c00f820e8f2700f43c94cff831624b267ec799066e1e5c1998a8899f70b8c42f825699f30c4423c8aec97571e2c620887c8e6b1cd45d54145951a05125d9ca93176533de2f98b2c99eb127c5b3486b90d621f2014c3c900520efa679c33115d9315e595879118ad222e62b8b2a8a9f0bf42a7451f8a3e222a677c59514cd12be67784af096e172a678c42915d533be2ed8b2c96db07ec0138b6c95d70f1c5ab83c8862f0c2c18b456b8ad62baa547c083046d09461288a8e80d3029c034825899db0c4c21e4ceb84ce08040c344979d6e123c24b498d862226340938aec99d30c3c21e4ce7809a07da672c2e50c01338e2b6821e99c3176c1ff843c9387243c4e14cdf965620f45c0868c99bb0f341c7838711a215d45324c738a9a07ec0268c7299b72a4c583402783f6009c0f94cd993be0c925e7c649179e14fa66bc28519ab2df40fa4ccf8112333623e844096eb) (ReplayFast.packedGroup 6 0x361424242df9aee0b7c27f8bcd1b6d12166c0820c85bf068415b8d771af22f3416f80c106290b7e65f83071925086634b8584834335dc5958db509fe35e43828c93025232ac42f86e4813302646da84ff0342002c6bc87050e06360c6bb8b2b10be1b9465581291a2e2c120d0cd41069d030e6c5826d1b8902666d880991ad236c4150809912fa0ce410c82b7090a36c404c897d0672002c10c81a11aee360c381871911b223b40948cab01862cb419c8d771b06236415b82df0c56167c19d44859b161c1416f826d0e3236b46cb8d831b0a35dc4768129195620f4596862b06762b8424289db158a2e9c26885a91b92276c3e387c50fca297c0c08a169b9320cc4f9871d1b92297c17b843b14e135a665f830711da25f419c8d851af21c644b588d91aee08346c08bcd0d7d1c7e04381088b3f217c15b8d690f9e1f4456c859f04d21d9a315c6290c56067444b459f825232ac15b871f07ee13440458dd70bb60c4421e41a1965a03346d8809912fa0ce46ed803d0f7a0adc150885f0fba37641fb826b09a2022c2ed81a1088210f408b859e9bb723b46bc8d850e3208340218d809bb3217c0948cab0f7a2fbc3cb872f8f321cba6d8c09912fa0ce46db84ff1af223b41838cbf056e030418a4099813236c41a18d2f11a229dc68f4db19b6e13fc6d88d791bb20aec06083149bb332fc1838c929b6335041a747059b16002c13687048e3f0c94516871f0b0935e60058d850e0502666bc8d2f0132182c19c800b19263614381871911b225ac5e68d769af302643058339001636dc27f8703192636123e1c3f50f852ac64ed8a5e890b074c693843a81330c1c65f80c105760b9402a8dd3060e32fc268808b09de02640f8859e843b217c3724219843208741a2800d006636d210ec4ff0c160ce400587031926361210cc345060e2ac465f4217843a085c10c84849aab0b2c15d868c99af06240b581fc8c2f2a4c48c40ed8c2e03b23a3ccd30e8e3342643c9bb17d51006200838296fb004c6434af781220b520fac0550b2a07d45be8af697e70b8c0b98cd694e3354416149d38116176c4e949fb93f62402076cbf301d91946538865099ab022c4e945eb8bd62c3a1f0c2ef0bd6186c1f04b018efa2c0255bc3f319f101f603e809308022ada426c84d0d4908c611885068d0b163c0b889cb05d6015466a415982b2058428c8684990b0fdc6424d079d420cba5face8d0efa341a41ac7bd106a36c237cc39517ea1bf437c44f589ea162c1f049cb80aa163c4e54d53858600d464a4775965201fc3ba4aa796561e4455349cd939a35e25bdcaf516f5349624a8491161d323e59589510fd92e161508c4696bb01542804aa7954e2caa2d0c2c70b411676045859c967b033c1c14b3b8a8e2f0a537c2a10a7d29ae5468a6f14d5160e2ca858314c52c4626984bf17b923ee66a81f28f5f276c4c8479d9ca6192c39f466d80061f6a2eecf070ace169e50e8d248ac33c7c647410f8b2a2a4c02a854d077e0f0c087879e89bf231c5ae40a780e201bc2d3825c80df029c037844283a7030416f8ca1014617cc277831916762e8402582d4836306c40e944c182ba1582256c4d11aa1012e091804b023d0c8619989a8862b062c26041e189d60c820d0c1211679030e4768307197e04a4654879d018625f46a0833b1a92210c26f85251656068c2db81a1033a354c6aa866d03c21ebc25684b3062a0b0c2ee831f16211e7619d88ed060e32fc0948ca910862cac0608dd909de25f46a082eb00aa35242928d550f5e1e7404c820f1bb623b41838cbf025232a44218b2b01820b2c47d8b850981376e53288d103e102660948ca9060e026465f4dd991da04a465486fb118e13da652c01d1949375e0948ca909a2022c1838cbf018219ec2cf48fb91da04a46548307197e210c59580c111f5375646c86529ba7062c6b94d0389c6314a659c5b9175a12ea600c18102fa32ca5b1c5db165927b624f8d0305a9123e6288b62815f02bc40443d79d6a3adc2478c0113da000c1eb4d5b891a246c48b8d5a9ba335cc2a74dcf98a20b52150cb2d07ee0a84416454f8be6153a688c59317952e8604d846f04b9153e1fb8a4e892f227c5d043058a9e125a15ec2bd0c2215cc18247b9880a1ee2287c5150a1d1cbe1d689b517311c96392872f0dfa397a5b5c5ef16d532f602a8589077d06d6161843b0369262e27780a3063e32f2309c1290c2514e64c58538968705c46b14b1f898a2d0a265c409163d124e04384930996110a04cc1210132047a4e5c1711395290e1998074910b2214521881094ff0ca45e448af921e29fa027c04f1a220bac05188ae96b311a41948b589b9b352429249d593aa0b3a6e5c33113f92b0e59683ff1585372646785849b1321843ff4bfd8042008c5fe480d923a10244cf44d5804600746c442d78c360b5a239cb37148e1352236c47308da13c44064c0b98162ca237fcb290b5e1bfa449cb2b10be1a4a1c3c571070d21ee449887b1741371e4de8bea9b8b365c6d64dc3965a17bc1fb86a89b832fac4d1892715b136fe45e8bea9b7b2cb41fb8c9c9b7723445e14bd794ea2f5a237c067014e11ba6dcc3c7078216546ba4db389ba11dc5b34db190b220ca6d7c5990c3d33d61f98cf49b530fdc2ed843e9b4f12c45754bfd89c633c20d4c1a917f9212618788489b4b))) (q (q (ReplayFast.packedGroup 6 0x89441381590f22064441e8cf90bb6333c3cf89c9008e051e116822f14f5011e171819119f2176c667879f03ee16543c8883d130236a4674831303be0bd435d81610ae615d40a383611022164c19882c114f602bc0ad8229093e0b0c17d866d008e03ac3a6845c83bf1e5c0c882e3059e346c6ac885f185905863eb85cd093e00d40b082c282b32cb40ac8bad0bb6172a0acc05705c60f842b68191107a33e42ed8ccf0f3e122c0fb85870af21144187856b0aa21104047808b010608bc116869b04fa077c3af803502b20b0a228ccf90bb6333c3cf856d107a2bb44c087b91226023c117822d0d3609f40ef875f02c200d41a488f308a2146a2a8c82703220cc42a88bec8ad718342b543e1965a0f84586818b05c620f402b8d5f0f6e33e42ed8537199e2d2c6954d5f975a062c1718d051b490f8658682a1042a1fd41f08d528f6f0b8c14e877314ee16543db820903ed14de3eb8cf904d6176c4f645338a6614dc47d4d579b6e0a846da462d8c5a2cb22adc1910ab6298a598c3ff097e2cc26a3c64b162d345e6c98d0f84da2dba664cead0e963b042d3cab3159e169a550cd7715412c063be8b011d86036c1f585a68c87190c7508ea89227022c4894cb9893e0fcc23a4cb380e6343a64dc79714c9318641e8c6080db0814026806c974b354403b82c2955f391c37d4471907a2aba0a5c2cf149a227c0a5446b88d62e942384c93859e0cdc5914af188520974499400995222bc400442bf8c220afa323c5b51b85027e04f864697eb392430a4b0196022fd263ec9db10be10da543c58f0be921465438ad713722142579ca9115e501ee067807a98bf2ffc37e8726989709a466447af962e1ebc37ec6fd1cb52bee01982c28bcf1e7c63943f9919e2bea10ac0a107f208521c6c9330719097604d85e704f20972619c40b05852f9663782d4974f2c8c56c4a858ee62b5c5428a0683c3005c00a88b703c120ae5b78c2a825304a44158d410c252d863cf8c5f05a92c1616588410aea2352127c24f04a607f2570c5b50b712b162fe85f1147517b62f285ed126528662108aa914312a86560826d16dd17d602a82e50be9289e65f895f0c79288e46e8524943310342aa447989c6007418c8cf4816b11f423c80b492ff27444d689a88dbf237436f44b5831612d24bdc4d11a8d25de2ca858914cd121e1028201150112063cf8481090e2c3a49dc08f193523b659685ef0a35234e368896a91731a844bf897b05e122a630986de91070ccc332487b93ae249c4ce48139b1609b46c98c30860f0c1c4158d4116391c0646e8c2e83431c040d042198d961b44381896b043112261fb8488900f29d46be432d8fca0cb23d7ce7711051d0673b88a88e4f39dc3a047259cea22a2390c9770e491c164bb8e60883b107439246fb883a39821dccdab07710d3e1a78d828dc30d3c6c2400b869e002a19cc3391b051b4619c8d848d970ce400546bf92761b42359c93b1b0104a609486ca8c1704a43054307860e1b2a279c789189502fe43d82ce809f02fc0274037831600da1fec3fd0dc10f8600a8c32849b0ff4126419f89e60f820acc19f02b10c5618a8b2a85af164c16b469794ea355a315cad7143115ae164856a80670d14019440181a2100208ec05705c60474393411b85c6029408d872c8b3f32cc59642bd899e0af226ac31909a90b7e36b87d10cd1012e16f82a1009615da2abc9db149a26a21a5c3330a890b7e0258cab0252324c6da804b195604a4305833905be1ef4253883b0f221a32025cb2d0696012c15086270f3512165268c68818322e44918cb880970d2c02582111659012e021834b1c7e26ec45e899f07f62fac4c884f1090a0b940608b2d03a60ec4051804b1ba11216021834b165a38fc65f8307090a0d2c1088b2c890b13f43d789bb117a267c1fb88d30c160ce45828d79031600f459685f305ba0a8435f848517ca1acc3cb87990666134403b8dd10a36354464a80ab1abd0d2e59680431c7e0d2c6da868705be35041a742df9af20b7a1a5c33b107a324c1838cbf0c56167c2a886970f8a1c842ab899b0696234a34bc7910c9118ae6498307197e15443e3883d0c561f143908b608c571e44324434b8c4a0d2a2cfc17d030a315a2c2c79f0a99026619d8d41069e0264242862b0d7d129e6a0834f067635e46da83710ca60264409848483431c0c0d042df86e2026432942198ca60dc20d0cdd506e102666c2896a80870684697897d0672129c0d08d2f12fa0ce410c87190b0a02640d0821909fe1c6416f80431b6916166bb8d8306762362253c7050e3225ac697897d06720cec6c240439a5e25f419c833b1446121465f830700850b7e6da8db7144e0b7c2538b2d118e0aec697897d067200f419d826b090a010c6ec84f709a60fdc04585db0212048c69644a79a5e25f419c8cbf060e2c14021848485bf18a45964219834234bc4be8339067635e20d0c1a11a820d3a0d0c0990016086404c81a105be1c1427f8db7165a161431a42199b061c0c27f87191b6e36d446c859f165a1bec34b80c30f22217c25387cf0fa20a4410c8aa100020adc63e80bd12e51bee65f830719251a5e65581291925167e5968db7018636d4463869719260c1c09484f7197e32ac37d859e8fcb0c1c30546978f22324c315c129152a32aa2c2c1a3056e189c4038da4890b) (ReplayFast.packedGroup 6 0x1b2c46e8ea10a420fdc746864b1ca63ce47648e3f1e2e20f424d82f50f8e2fbc34987ad057a374c6a0833b0dc21c0c78385670d3611442c1869109360bd441e87c70d260a842b38f0700ae2fbc19d8d410f5a06140be88dd1a5e17cc29083f71d1a192c7298f391d9238fc78b8a551ece074c36b863f132a00146e9847d1a42127c214816b007601b46a9873913161ca2002ca1b13fe08cc482809b049e0e943ed879f0d3a2044002851e8d370ea465f8f67163a074c6178645041a1c6439f850b0e922acc3ac89291e623c7c50e8acf1d823ab458b8b9118623034654882d0bb61a6a24dc4510b061a44697897d1d421484746864b1ca63ce47648e3f1e2e3c1c2b3833b0936015c22885830d22154c56c8d2f12fa1b2c19d8d410dc21c0c2b38f0711ba3a8429083f71d1a192c7298f391d9238fc78b82a103160af46e986a51ece074c32283a9197e2c74617820d0e321cfc285874915661d644948f311e3e28745678ec11d5a2c5c5c88c31181a32a441685db042a1a6a352cdd3057a062c2f983f7152a298c484859502d607dc68a82030f622bc44ff86971999126e6da86e5094e234c39f86531ece126a34dc03309a2022c5d2861d087e082c61a43a98be60fdc1d48a1a83a725f436586e10e063a8446987190e7e142c3a48ab30eb224a47988f1f143a2b3c7608ead162e2e442c28b1d0c2632fc0e98ca88b0b30bc40943a98f62127c689803b153e17321d3c4b1001a004c21d88d101420d04418899d006213c42348111074e0ea42c24697814212c2348c5530fba1f1c56c8a771a3d160e2c187c70d76249c4394583907a11442a9858300ae2b645f589db10c6297c4ce82250d22258c4b288a514c6062c2ca8d4f03ee05cc1048ac7146a359c2d788570fb6203c352458385ba1f6445287c7044a2ac22a9c7c50f2e2fba280c9bb0296079c34887070fc21b0c43e445180161ac2149c29318250c866c98d0e8017002c171805706f5002e00588230f8e1f1419088bb14ea2992190c00b10461f1c3e2850100161f1c3e2883d0e1a1c6c190800b0f7a160c1718b2d08a210242f984e317420d0402b8b19041e362c41285531a821f946a48a230d3634bc58e87150d2d1406148850086432b6462289b503ce0c8238acc2f1856364c13e469b94ee222a228c00b0f7a154c6a087e51a92288c4128db50432234c3298e3f083a160c7508f391ece362c41187c70f8a3b2456c8b21191a394c697864b0d362e4446e8b1d1d1a2ffc58b8c2f0a423ab46c987491d82343c5678c2b08a11a6e00587c50e36367a2c1c00b0d3605c441187c70f8a0b8c02b8ad90b0623ea34dc69b00161f1c41187c505222a4c531469b80161a6c41187c50f8e22ec53a8a648d37002c41285530fca35046a48a230f7a1a6c46e8d8b0f8e1f1438a8d2f163a30bc6c9827d18561a7c34b41fd858605240b58d3d03f91a5e2b38e53001620946da85530fca35046a48a230f7a234c3298e3f1722192c39282190f3a2ffc1a088dd1e2e3ce47b38b2d1b16208c3e387c505c6015c74683ff097e3a5475787510e3a257c7838b010f762b641b98a6514c632a42ba8595007a0d6434b88fb043e0c3c0b282c310ca23bc214471d831205ac56c89088e2b002c41187c70f8a2b64646469b91ba002c2cb864b1ca620946da85530fca35046a48a230f7a234c3298e3f17221f143e38ad917d626d47468b1704321e745ff8ec91e2e3ce47b38d8b104632342b38d2f163a30bc6c9827d18563a547838cc48d330e543a0468f902216d4676466d937622f42ab465f8a662c9a2d3cd350d19165e45e8c868b0f29e4663892310d115e657a8507113e28ec51a817303e914d65c68d468a63391c14b41f38a6214d40f9456b985e345a2b4cc2f1581154e38e8cbe8aa306440c5868c88931e5c48a84490f0d14065498a62899f394c72483a118be396c3a08ead0ea21e0c2d3449b9722142c58b8cc886f705c42c788fa868f0d1c32042978e0a1eba13ecdb51a1d09ce05185f3106105de5498a828017002c4da82e30e1a1c6c38a865f06f633dc596817708ae2b620bbc9b5134226a4108891711cd011e01e80411815002e00583f71659002e02384bf00161ec402384d305c620f426484d104e62334596827d0e1a126c04786bb087e0cdc5ad8b0d02ee345213ecb2d05c634445ad851084e7011c269871b134104165f589a109e2293a005c2e300ae002c082827d03ee165427c410580ae0b8c0b0400b808e134c46e82e300ae12fc26484cf09a220b411481f70a5e07f42ca81730016015c171882d0452154c0fb400b9e720a74697800b107a2f6c08284df052e23d44e78a73146e15a4522884b0d321b0c60b400b8afe3d9c02b82e30a5e159c78b81f702ee3b246a082731e0e002c42f8d8a80173a347298e3f001632a43058d490a4a1b843818613185e083438c864b0e7e142c6c98c3117222c5c6628e951856280c38e8c3689172b3c228cd0714310e661d28c2307310f8652e814a845b217c1bc4229832208b2023cb2d0bb6011c1148311040a08044f64229808e1ec45764047808e089c02081e705c6015c114827d03ee165427c829d07321a3c2cb83a509be15d42e6427d832208b60c58b0c84530b8c02b816083bf0c9c277844482c3063c2804159917e0cdc53489f913c5011e596805707c2)) (q (ReplayFast.packedGroup 6 0x1e042838a8d102e16fc3ff8ae5130e1c223f3cb6708d22d3c129848116ad1a0624085be84472cb411186808d3b2cb41fb821d075a1ef43f683370f2e1edc19988bf112620fc1658b290f6600f43f3821d165200f41d687bd10be2cb42f984e306821a7429e47e7933e26744d589e115b6220428389ee8e5f13c427183248d032ca434382a10fc21cba111cb29044618a434341cb96522eac45e8a75123226ec340862b178e051454887db1a72282c63081ca8e5f217c54a85530e5d1f86271834116991f763c186fd1d591d0675085210e911bf639286fd0e811ede3cc88048f0f0f4c27d41cb90fe0cda065cb29007a131c59684090be6176c0658ab7058e354428d8787144a1e7c0e581dc82c714540b147af96522cb42e480cb08161e9a146c5db0f0d07a66978d410c260cec46e8db504ee25b43de83b1058e33e40f488ad1126168c3f587ef051903463e287971619027e068809e8d3b3514600869c8f370aec4f54787858e1c32024c0490a5d11f604d847d13fd118e2318aea8cab320c2ca854714c619546dd410589c6163c19381048df71a4404d86fa8f03320c2a38d6c80db10a403682d48ea30d042718cf10b1a0c642a38dce8e9b0c645fe43f38bf20c9c1f989c083972ca426181cb0156066a38ec85f13a91c6e0ae82c714f51c5e5ef88c88e2b02940da470f813600c4418458d8f46057c5e888890b191c3601e8a208e0f2e1c24184808df7337416a400f840a320c6b6800f0aea0c4c46a46e58032006c1f346e18bea2cb235dc13b0f3d1a9669288ea8d3b0eb43e682ce88273a3429084128d372c3c5ad879f010e1264220462b937218aa348c3f7093e27fa09dc13b165100b60c6802c8d1320fc53989b28a7b08944528693066e30844408329160a14f457546658626290a32cc4f1172e2482302c8bf0c09193e1fb85a91a4e262c25886888c7f0644590462f86a236ba2fac3f710591776286861e8b3f015c2c1c54d16aa366a2b5cb81066e0b3c3da8b748ac3015c2ca88fa8a6f0ccc4984501907a1f640028451107a015c3498bef034a2d0a24dc0d508290d5e572870884f70ccc60f414b85ba0aec15082ac820b320c67a4005800a2cb2004c4c310ca0d5c623400580120fdc00281050f8e17cc2cf883d031e16d42c487c500ae29d4442827b0b5e14042a68c830a26080427e8a4e820b00243e280050f8e114411288bb1232165402b854d0402320c2f983f71376052c289810480130024228883d0936189c349451f8bea2bda24dc005001211442f9818f07ee20f434982a105ba0ab457082bb1755002641e84510d26002424d45138be6121c2a6449b800a114441e80570b2e26445f784f10d26069427c83f70be61f646898659149d047e04b811e89171be474a43b39a92288a0a5c14b1a9908960c581911149052e112814a874734d43cd43998b52228a13dc1ab035e1f9a13bcd8b0ad5079e46e8c2e82b31f9446988dd0b09001e4148a62800b114400280070dca2cb431483ff1059002631484bf07fe0d045c24007876606440f388c715262a7c59684510aa60894002883d00ae09dc25484b30c1e186c31486930f8e2e0413d86251b2229cc3e6889d118e215430d860f096612fc0c88a9307ee275c526800902b226a435c8a3b135e2d445718b39000e0e8c499854d0ba634ea13dc5f31786374424382db0a9a0edc2bf851284ef2cb41fb882c83cf192c0028e53076608947b38b2d1c7e114441e805709161894254860f0c3618a46da8693052e129c2a987c7170234bc19d83990e7e2b644be86d112d6194c5c88bff03ce26d41998c450e1e26a20f3c5671c7e394c4be86d112d6194c5c8819111ba2b6479c83ff0c960d046a08d8b1e2e3a3458b85f30a4207c43a58f0704ee192c71f8e5312fa1b444b5865317223a3458b85670322237456c8f39097e0ffc1a08d411b163c5c5268497017e0c4c13d8b5103ce0f4c1e783d11b262dbc6158e951d5e2c043dd8bb7093616540ac8a9f16e603bc0b98b9f186d126e2a6882f16b618ba13bcea1090e3ab42a68ec10b2a0fac54f87591786363449482770c9e3cc465f8f1f163a287461780db1b2620ac683448b800a2cb41ff882c83cf079c6174399844e0e62238c6290c910ece0028341165a114445286290542138c5a64005800a1ac21d2c81511710a5e3c888a483cf184c4898ca8800b2cb40028a9303ce301c33241e7800a079c2908ea11d1a3ce47648e3f1e2e114402b88ff17b60a5c00288ff074a2f6a14bcdb50dca22946c587911ece3504253833b1a5e1b8446e819112d6194c20e850b0e920ecc1758cbf163a30bc6c9827d1c8e0a5c7568ec1159e10842ee43b39526231c54f88dd1a8217cc3c085211d423a341fb8f391d9238fc78b865912be3c1c2b38ab30eb224a47988f1f143a2b3c7608ead162e1bec72383b3143627fc65f80a512da150c3778ca887671ec424f81f707662f0a1d2c4d307ee231c54984510d22062c54f853683cf2a4c2c34005800a11442a98d9f136a1c3c38b84710d5e079c5cc424f9e2e3c1c2b38a1d0eb23d9c2b040058b063a842908e8d0c96394c79c8ec91c7e11443488d2f11ba25f400282dd05d61b9465f8f671b160c1c6a084a711a62c7439f8585185e142c5c88d930e922c5c13e8ead18563b04245400588a2160c3488d2f12fa) (ReplayFast.packedGroup 6 0x51427c8a91029e35343cc8d131936247c00785211d423a346da833b1a5e25f40b48219184e234c329879d0a161d246c58e53110a159c7838d41165a0fdc2f9847d11ba3d9c79c84e30682144c5408dd1021e015c17e8cbf163a09dc29a8ead1d820fac0ba82e3107a16c42d787d9132e046c3e38b5882eb32ac1b983a1065e036c50e875b12523cc478f87af1e2d053e3a2814e82d3003c2908ea11d1a34bc4be833b0da223746a0821d1956184c617820d0d961c0c6da865307da309c3ce850b0e92351442f87bd1ca629d47838b2d07ee17cc79c88bd09f218ac48f87b70f660514548858300aa32fc0a7896d171a351c7568ec107d605a400780ca82d33b240588acf0ffe141c59c824f10222b94515887f11c21ff20a7ccd319a206e43a387431a6d02c64e889ad1341013e2f9805505d6262c02785a903f9011e6da8b29043a039c00785211d4234bc4be8ca90252234c32988dd1a82184c13b8e8d1c7e14c47568ec11c8e192c10c87210a161d246c58b2912be2cb41fb8f671e723c1c2b383eb029e3b24023863f0ace3c1c71f8e471a8232a4596800f07ee17cc23e88dd1a5e3d9c79c8ea109c6121c1a084bf008e2a4c46384df01622a7c65f8d8d178614741b986150df20cbc06d8a1d0eb624a47988f1f1e2e168c11581690a46146a0a7cf071d422b3c50e85550eb62aa4494832f1e620e5478f861502233c5c1b98b71197d011e78385211d1a3a84615832f01b628742aa875b05fe24a43b58f310f76011c78f40e78f16072c6a640b180aa32841db854c80d33a843ee40479e2e0dcc1f98cbe801f2cb41fb8b2d00d20b7411185f318fe2cb42f9822300d20b740588b930e5e003c17b816b15b2112c3e486ae801f044402388d109e2062c6e980e700d20b746e988cf11a22cb40888047007a0aec108818b0f2e22fc19982f51346003c57d84d317a9039e4bd80fa81632cb41118069008e084466c818b02961874088803d05ba0a8415f82bb0be602c42ba8dd3026607745ab815f02d60fc40738a4709aa03ea058c2bb03160b7465d8d6d01621a02099c2050d01011e59683f7165220f464886c70e7201a416e8dd31b2a2cb402385f308ae088c09984e30e9a103c03641339b3e13c42078cb700d9044656d8d5b04222eaa034cb2d07ee08d46da8d2f12fa088c19d88d30ca6129c6a08b2d0be623747b38f391d4201a47648cd91ca61e7408884ef0e5e32fc46888cd119e22f458e8b811c7e09dc3258b911856391c5ff86fd0e823ab43c18acf0842159c7838a1d0eb624a47988f1f1e2e163c6288187004604cc0c887b5185904462538db51a5e088c19d806919b21e747648235165a17cc7b38f390ace356c08882250e1e0b8c783814f0036008c616414f831210a40a78429032225f446986531ca638fc5c8803d1a82362c46e8ea1115a0b54036804d09f60dec6dc8cbf1e2e0c7c58e814904ee133c1b98cab01d614ea088c0691ab6192c2538db51a5e25f4111833b11a6194c66c879d1ca638fc5c88bff0ace3b2411a8b2d0be63d9c79c8f07022204cc23e817485a3138c1ac837e830f11f44bd82d482eb2cb421480e7114a0b8c07d814f863210946d340fb885200f416a879f00da31cc3c08595169603ec6ba838a8267080438d40e784462cb42f987970f320ccc1d3803d08522bac194831918420b54036846f001e039c566411192fa234c3298e531c7e2e446a085f311ba3a840b58d27197e2c7413b8c2b1c8e1d0437e8ab31d5a1e0c5678a1d0eb624a47988f1f1e2e163c193851502c6320c29c4069846a088c59685f309c60b5c1a0835915b616fc01e84c700d206440c4822516421c3c23782e30e9a04443e28ad914ca298c2ba85950716163462883d1079e10a416885c2822308d4111806903222c843a6822505c62cb42f9870f098e00f456d8d550ea2006c6164069846a0d642718223165a17cc08887c50f8e103c56c853d02221f1c3e28ad9165a17cc11184e3081e08d456d816b0bce05ac01e834105ae138c2f98337184222043e6832911ae1d342348cf115d61e7c034824302ae1c5c16d818703b205d40a781328bcf22945908a6305c61d34698453d8e1222945908a6305c61d342ca85e6822308d4263803d15b60d642718223165a17cc3858235098e00f456d84e304462cb42f9840f0d3a2cb42f9822309c6103c0b582f7046a00f43cc83330a7a1abc052811119f61e7c1698a7b001e1e3a29ec2f70f320ccc0b58235007a0d042718223165a17cc56c833718422fdc46b874d0a7a0b8c034470b8e1e11bc34e8709866e30840008c028d3b2c846aa87b5015e1d422dfc68915b622f427c8a75043635340a28c9b15222854520879918420ccc3e3897f0f662ce2237c2f50e2a1aba11ac5bf04462ca4363883d181601046488739165a17cc6ca874d046a089438782e3103601b211acb29107a32444da86c7046a1fa43ed8b5f0aea36543a68adb09c6302c020873904462cb42f9840f0f3e01b44e382fd08dd16fe594883d192226d40688d9f0e221c2c45286af0f322e62237c4550b5d103e04d846f1061088e59683b10d3a088c0a585bf0b7a103c20887f515f516fe2df873b0e5d16fe596869d0762088c0a5861d05420b7415f885f0f7a0b4c10883ad0be61a2439d83251ba627844e887e70652308441a8c0514ca))))) (q (q (q (ReplayFast.packedGroup 6 0x163c2688d23020e34644ed885f020a04ec62e80fd0c9a0502081c08d0f2e003c3cc8a4d0205050e0ec84d115ea1e5c3cc8a4d007a1ef40a188bf14b6292435b808f1536346463e81051b3228f407e88990f81050e3cb8799149a040a083cb1510be0b4a081c9db133902363de80e7001e3514046883d14ba2fbc1148835069a2b6443081e6811b351401e87bd001e040c56c8a49069a023469a87ec8207039c6a2803d0f7a003c5968a6314ca32345468a910aea041c0738a65191a1ef42ba803d09a2040c5eb8311061e1e7c1a681d7162a02040a441079a32276c1d88abb10be1fb40828dc103ae0a2c53786e1040e0c0c083861d0c22050a0f3cdc717d626bc37a8a6514da27ac40b87ff02be2b4c3f94103810e040c65185a681cf003c59680e7068616240c7803d0bba088c31388a505c6217c088c4d11a46009a073c1e7165a089430c860d05d601541a8803d0686162426887df1a46338c073830f07a20f3c0b5811118e22c3c043849904e108960f38b2d0b5218ba0f3c00f165a088c2b6803d031e1b8430c860d175a189c45282e310be35cc0f382cb107620f442082c5040e15b401e834309a21f7c67189e506260f3c2f68933010e2d6c13c849901fa11cc12c881102e6294c5b941e7801e2cb4111856d007a063c1a1858909e613446918ce3079e0fdc34d854d00ae079c16285ed1266174c25d422393b61e5c5308799149a26720f3c00f10c6276c1a1883b0f2229dc14b8c1110b61f143e387df1b822b643e98a5f06262a3433a81e6843b1a3c50641e78ee62a143ab8811051e079c3ed409381260f720f4c4d1086629c20f3c6d50e5507664ed885f152a29742a98d3e83a712fc4f441cb8b1e0134641837b05c608920dcc79914b6155a0d4c8cd1ac101064508a9301a2231c5d18c01153e0f54526821f16a2010435c8bd90c0d061e3c480d10d3d05d6268848e82d325a460c416395e20e2a007c6b1001d0556596850d02aa057c5898c80829f1ffc1ab41118b12063c1cc816b18e9043e5c38483026504163de885f05a5039e2d484d10692212416140db8c16352447e863d03ce0c82027c8f7148e1352007c0db009e003c3c88b2d01d229dc31a8d1f12ee00f44688c51179a04142f984d10df5036e594804f001e1e4459680db0c6a0fdc3b98a771a3e25dc328829d15ce23444668c5115222e045f7850110b604142f9847d149e1a4416a84f109de029426a8a470e56283439b80e6820b0b7440d40e795a62b5c59c40db96521e4454a404f801e29dc3c88ae714ca233462b404784de10a2007c047165a013c007807707ee17cc23e803309a20fdc5d28cf91891013e023818b165a0b741fb804f01ce163c19388f918f6345406d40e7809e2cb400780470542039c0258ec90ace3c1c71f8b2907ee17cc23e82dd1ba60f9c19d8d410316148474688dd1a5e3d9c79c8f17000a074c7298a93118e277c4c18b21180205dc1d488270e4609240d482450b9e1f6c45840db925a032e6d98b5b1b79013e5968047057a2ca40c582dd07ee17cc3de885f0a02013c2c783271a2a02d4236404f801e2cb402380e71e0e0a840258ec90a423a847468d2f12fa1b2c19d86d10e0623746a08ca90c2630bc1068e3f0e321914594804f1a5e062c59683f70be6237460684ef131627d41c182b50a361ec46a980ab14f5013e618841d0a161d245598a950f7a140442f83f70be611f416e8dd307ce062c79c824f159e3b047568b171722394c54988c713be2f7426f8a9907522fec4d387f7051e2b9440b404b8c521f82023c047021e012c3258e3f0ace3c1c19d8d411b6a003c2908e8d11ba34bc7b38b2d1e723a840278191031a06241d88b210132394c3298b910e7e2ffc58b87491d5a3b041f580db065e0414615404f867635040238db511ba34bc59680cb020a3c1c0278ec9001e14847508e8d008e043c0258e3f1b6a34bc4be833b0196234c329841d0a161d245598b2d07ee3d9c79c85311d5a3b045678a1d0aaa2aa41978c2b1526231c54f828c81b73c1c06d8a1d0aaa1d6c55489291d923cc42718f1f1e2e0c9c2018c9e820b09dc3278b348197013c764800f008e043c2688b2d07ee087465580cb03d22a6c65f40cb9e0e003c2908ea11d1a011c0258e3f1b6a34bc4be833b0da223746a0821d1956184c617820d0ca6107428587491566217c59683f70be63d9c79c85311d5a3b045678a1d049e15542c783271552160c2cf832f1856277c1dd8754809f003c023810f09a2012c01e8e3f0ace3c1c19d8d411b6a2cb41fb85211d1a17cc697897d11ba3d9c79c8ea109c6121c1a083591a46013c007821d0195013e469804f0ca632fc20e8b1d0a1609dc3a485311d5a3b041f581051e2e1d644948f311e3e287406d832f18562a4c46384df153e2f5c0ec821f1b1a0c3c0ab839b05a104162718327020a100c0b18c9e821f043c0c88d4c821f003c2908ea11d1a36d419d8d2f12fa05a410c8c2711a6194c3ce850b0e92362c7298a750ace3c1c6a08b2d07ee23747b38f39117a13e431581451522053c0878ec91566044427c8a91117a0514315810f1a9a344c48f8169165a0fdc2f9847d132213f469c8cb71ba2293c3cf854d00ae046c12d41119956184c13b85351d5a3b045678a1d0aaa1d6c5548929065e3cc41d081111e3d043e53a862b117a) (q (ReplayFast.packedGroup 6 0xcc1058b2b00ee00cc0ce81e884170a34105808b087d0a365ab816b02ca0b0c25880e512c23212145c3f70be61412140c6d7046509e62f9851a84eb219c4f08af284e318442eb85b884df0fdc4fe8ce71909096e3f2855f197d096679c85fe849f231c686404784ea011a124c9db1a9a1e3432d82250f2a2932122c1a3034a299211ac2d5075a0de2116c85d10ce2ce2115cf0711b5089653e88bd14c9088e21985c684432b6440142098412313210ec8d1160d08262488495166d079e2c7864c83b323746e641c582560d7a0e0ca4915b103f646e80fc837304ec79883e50bfe04aa0c3cf0b030d06be75e82fe835310343ad41a7881a3c820c7ca1d0eb5061e50e8f2082c33abc76141559d5a1d3a0a5c6cb0e05050e7b2876082833d94373413b9ece1d8209ccf670de104ae7b386e6824b023c334412194ee122208fc0cf0a3d009e2c78026823b32bc32a41118f8a2dd2083c3f10439041624b82ce8207018c0358aa280a3230c02840fb93be1962073cb7f165503460118478813b033c04e408d81a22caa032c4b51655016600586be80830cfc3e14033801a00ca005c1290d650026007800b165a03ec0048211030d002607d800f165a002c00488cd119e2e04108808c8013002c5968009096e17d2004c00b068200f4004800f165a0ffc26180fb020a348c4ed821101a21a1c083860f0c3612a402080e700b206443cc85570dde040c01e858f0222047403284d88207001444681030e5501660048b2d001603ec5f08341020a130c01e83ff14ca15d41c582c70bb6022c3d184410212057402c410385c61b6456c81910f320cdc6b98a4d113e1a8c1898b510852176c03840e780aa1e1c17585a901ce35cc22d811f05a9010600480fb001e2cb4005821101a20d04261804109be30042808bd7149a040a083c00b06822cb426183ff188d04160078a75123226ec6a68c9b0371040e35c8b8081fb0cb429240fb965a002c2bb84b70be9039e0c8814914ca0c3c5eb4065879e01942a640e194da2a3453440c185c608b204cc50b0e95023658689f3066d019634d8b5b0d49002600580090c4a2cb2004cb2d0c3e145c005851907fe0022028c9d71136240a005c00b001e31a44918927011a003c596806500a20b8c11188a4811b29d445e833714c9021e17182dd1149014600588bd00a2003c0058b2d00ca31a4493892313b618ac058822310c629ac452885b05261f8c59c808700ae003c005822314d602c45968065114a216c31589db10c61f8c6348923124e29d45f5808d16722b4c3f18a750eda2832046c2cf066a237c408408795a616240c7800f0ad6021c33b81af0749021e2c4818f001e05842b58bf3041219dc563867d05e10146005800f0132003c028800b165a05c44108c6907f6134c0468086813322f45f5408d965a14342c4831b18b2291c095812502aa02041aa81a6810f16240c789db11f6009c02b835c80cb189c1d140518016003c04c818f05d6002c0078b2d0b5232bc6b980510cba2d7433188a30b3210cc18682d508b6021c03280c1116621ec5d94065917a321c5f58589031e26c426980650ac61864306808d0d3502666a687970f321212046c4e10926038465e4065838a070407e405f8bd20bbc27a402d804625ea005c00f00161e5c3cc802d13b61e2452f402d8c960234073800b0f2234bc4be833b0da225ac0c8803d11ba1e640078797149a35046c58b2d1e7238fc0218ec91d1a1344783802d1e2e159c7b389db1306297c4ce8e530f8e27cc468873f1956348c2858a9b0c2632fc61785851b262e4458b8cc51d2a30ac1fe827d115a0b746e9402d89a200f40078a4d0b1e1a144ed8a5f133a1f1c36c89f311a2348c01382e305a6317439486bb0a99002e073800b11a223344678b81005a1a240078b1b121e0a0460e876d09a626ac007886315b6355401e894d1a4628245098098805b00b4073800b119a233c5c08d55007a02343da8cbf118e23440078b2d1d923a342688d2300ca05c42f8858f06f6100c0138053045206240a4805f1221019678b85671ece03ec41e81a919be08a42d38ac91ba619540b982d500ca1c7a07dcf071ca638fc021864b0e7e142c6aa803d11ba1f946a08d4914461b444b587b51b163ce46558099107634bc58e8c2f0b0a364c5c88b17198a3a5461583fd04fa374c45640998f6a169c34685511932374c32a82d4805b039c00588cd119e2e04468834d007a2cb4268802d0242021c65185a7021100b601e84d11a4616a4016805505d61e7c66b810305862f5c4b08bd514ce05940fa400b9a8202346c580e7001e2cb479c8e3f00863b24531809901ce298c0078b2d02e217c407d883d17d61bbc34289db1af6002c2b082dd0c9103ee0738a630b2a02340078b2d17d6134c01e8a65191a2f5c18881050576062c69a82dd1ba6326407d410588062294171802718f6052204ccf170ace29945498f67191a15d401e8e531a5e0cec04c864b11ba1cfc08280e714c629940078b2d05d607d40b5802d17d6134c0818bd6820b32fc4ed8b1d07ee0c945f58585185e3a342698b911b26142c58b8bd71e0e33141888e95185609dc13e8d570576062c16e814b1ba60afc30e8cbb006e1a6c04381390211040e2d48220811b003c0468143001e07640468191007a1ef4007810311a222fc52486db011e) (ReplayFast.packedGroup 6 0x1a6172816c805b05041af400980ee34bc004855f197e0c1c46e8db7017600b413b8d41163900b6054800900ee2cac0c588bd017601d415d82dd0cd6031405785b311a200b4054800900ee2cac0c588bd118e192c7298e3f00861cfc6db8d2f0abe32fc183825b0176234c3298b9117fe01d401982bb05ba19ac06287a70ace3c5c05786271e7216f42d685b30c221874066803d01022b6c78388d101ca03cc0568203040e0804102821701c62bc405b817b04ba201c03482d5090220440a88472815b159c7838a7b0e2e2f441eb80690b220f4c05b402d95f602b4055837914f600b43cf40bb801201dc03a80a91656062c45e88c700660aec16e866b018a1e9c2b38f17015e189c79c85bd0b5a16cc308861d1ca638fc021864b0e7e033401e808115b63c1c468825b1a5e157c65f83070da223746db83ad15b20bdc3b687bf1a8235cc2cd845514aa2c741eb80e501e6281c5068c2f148a083439e865317222ffc05d8203040e0814071817b016e01a44b68cab01ee2ccc07883890376090205dc0a9001201dc595818b117a231c3258e531c7e010c39f8db704b634bc2af8cbf060e1b4446e807501020eb46a08b1d185e08343298b9117fe2b6c01982bb05ba19ac06287a715b21db422a87bf14aa2834522873d140e0bdc2cd80e51ae60f5c2b38f17015e189c79c85bd0b66184430e80cd1e0e234465d8a7b16ae15c412982470d5601a44b68cab01ee08bc0758b8b01760bec24140b7903a1642034cec90c9638fc6158e470e4a1d2c559875902760d7c09585ff1e622efc5678069121e25344d140af80122cac15d8944815301d40408009165601dc15d818b007a0b742f988a704222514335861d0c2216f4062832509e2277c4ed815703ae07742ba8549015629a46898afb004a35cc079881d1a5101d60408009165601dc15d818b015e187430880c911a222f446688cf007a00cc56d82dd0be619ac0b480a9136e01d41018201016e080410188bd11a20bdc3d58ad903760eb40b140b78876166c05b857514aa1e6c1c5815f15e20eb460a8ba6816f0814100820704062b6c18f888717aa0c4c4b4809b168a11d41d684dd04ba2c3a03ac08100122cac03b80af0c3a184406488d1119e22f456d818b05760b743358169015226dc019803d0e2e0c4c087807516a20e7c05b81ff02d610ea0b4c5f3007a0aec0c5890f123a0ccc17b859b110e0c5c18987170406081c100820502d21e7a054c009165602bc314807703160aec16e85f3019223444638033007a184430e8081134613c44ed81fb0aea1e6c4df82c506fa055c21d82f701522b641d68af108c6095a0fdc00916560b7406488d1015e22f40408adb006600f4308861d0316043c101820102ae10ec17b87ab15b2057c0dd83ad140e2bc46c34157840a080410382030e0d043e2f9800916560b7403b80c911a2231c0408adb006600f415d818b03ba1c5c189807518a231bc05b843b05ee055c054823515b102de03b80091656020456d818b05760b7405b866a81c700f4499838d16a215c459240c980122cac0578629010201dc0c582bb05ba19ac19289db0c3a184456d85f301c62f9c064820109e208142a740c981920b7401e82bb0316075c38b831300ea02dc0fd843a81c70c944ed84f105ba062c4068d73016e080c1038205021d02de16e803d0576062c38b8b57062605ac443859a815f002459582bb128902060048b2b00ee0aec0c583f7015e234411882450c3a18442d688bd007a13443868d23144a15d42b8879f03ba057c0558081052a166c07280e31b9602dc036408189a20fdc59582b3066202042fb8c94848b002459582bb128908c62ed83f70be61aa2057c23109a200245958077057a0fdc0c582bb0492189c30e85ad0e1a28942ba8a690b2a02bc122424980122cac15d8944815f0a540578adf140a09ba122c009165601dc1fb818b05761c342b884d1057a0acc198808b088108c62f9851a83732efc79c81b8816f02dc17d422585c6317205cc9df120d020626883310102110c220831318c901de11288d10462002459585f305ba01dc45e88c70ee62b6c53b83f114b2291c1898245033a05ac5ab83790faa095c05c842904920b542688960848b002459582310be60b74122801900422252122c0091656229c118822511a2231c122861d0c2201dc45e8a770ee60fc45238adb14b20c4c1388165019a10a413c8225118e01dc53b877307e2291c468859518a2135416a427987b60bd448d8afb1a5224fc4d142498632092419e42719656033445385f305ba11641bc87d504ae2bec18f827116560b740d2897718a2206c2148249187d09c65ab80dd01722bc46948aeb089630fc6ae896107b626dc48d89a284931134575424580122cac16e818b054508960048b2b114e01dc12286290ee629dc112891b127e267a122c00916560b741518a77048908c62528009114e01dc1d68ad9044b1dcc56d8a77100622045088b07122e2854351420b93b610da0f4c9db121e117a03bc00907ee09e459580770be60b74138828b0c3a16b40f4800916560a2c31482790b5a18741fb88a714ee1dcc16e85f304e2089445e84f90492214448f85b7152211f405a89fd143627fc18980e5014a282c105816b1a9e02c428382310e5a1cac42e8cb716d9082e0048b2b05ba166c15541e989a2))) (q (q (ReplayFast.packedGroup 6 0x17cc59484f91a9a344c6e98dd1150213f204ec09d1659032e16e88f918f61e9c5a98647148e283204ecdb71952182c594814312be027465f80fd11a6194c71f8d8b060e394c5c880cb1656062c2f983f70c9638fc16e8db7195235046e980db11ca1a641698acf1d920d04314896f0fc212ac0e88d8c819736dc654860b16522cac0a1895f013a32fc07e82191c7e234c329841d0c963a8429083071ca62e441d083f705ba362c6a080db11ca1a64169842107c63c5c2c782e101950c1e4638cda8287050c596422b89de27041d58d8c82872ca432580651d9236dc654860b1a5e04a4469865311ba38fc6c5895f013a32fc1838aaf02862b3c169869917ea35041b941439b6e32a43058d2f0252086471f88d30ca610743258ea10a4223745948b2b12be027465f8307155e0e841fb80651d920b746c586f31a820dcc1eb8bf50c3a050c0328ec91b6e32a43058d2f0252086471f88d30ca610743258ea10a4223745948b2b12be027465f8307155e0e8437982bd07ca3c5c1f141438f760e547548aab04563c5c2c780cb864e23e463d80cb19fd027659582bd0be60fdc0c5898b0832065c1548a1b156a050c161803b07a611dc23d82d90c3a027459b842d084e0e1a1f2c2dd1ba60fdc0c5858f06f6072c17080b507762e1a1f1cf070ace063c5df83dd82760ea4095835e84873c1c2b3824287b712fc1ed42a987ee17cc15443db89a637021ebc3f710590e8e3dd838c841b2fd424540b196522b6c4da86c7117a214c10d80b1109506ce0c381b282ab08344a48154805b3c1c2b38bbf031e00b2186cb29136a0c3455e414393162ed2016c143075200b20dccf070ace06e2170c58b05c10c1e1f480fd04ee003c6db42e185c2345212cc2dd18b5090e46d8f2d0eba09641d141398d321b341e282690271051e290820c80bb176c2f8830700ba090c5be405b8bb6338402d814686af2b5c1ab43a59d922b3c1158aab1d521b341c68e8d04b61eea138ca7504e10c1e1a0862d02920c1a073cb2b0f22039a196c79f0b1e15346418057065907162c781c487470e941d1835e878b148404c43b78a1e354a0dcc75903710ece48789db136a346448a8c670ce216ba190caaf0a621a6474688e5136a2f7472940f590be03d215ccd411652257c65f8ca9062a2624472895d1c7e34bc24688bd1236245c492413995662b3c09c427184e222f464d866c84b729d424688bd04e2096a126cd41049908ae3e5875d02760d7c095822b04b10a6659589150d3e05fc0ca8797191d093646e895c838b013407d4139977e063c09c83a903890366595862903160ad406c85c483670ea409540ed849a03b472481b283d30a6415c832083c706b40f181e880d3067403441d98c1607621d8c7e507650966799825882733cc409c43a99e6209621d3ce490e090e9679c842282773ce409d41439e72050a1d1cf390c110556393815487432ffc3a4439d8e4e1d221cdcbff0e950836393874a8017002c1064399985e08321cac6f91d2d0e361ca8e968267080409942c5871a0b120acc0fd02b10e5e4a88c9285b30b64595429795ea0a5a05dc62901750e3607e8700870703f46a0863d0e022374560437f8c520c9203dc2b500f62fe45284379856a1fe44c780830325027e06a809f0585017e15e805f06790d7620182fe86af26f4539866e805f25cc017435582e2163c6b743518c522b644878938867b100c02482ff05ca062c2c78055080a033c0488a87023e07dc214831106363494101833d088a13841de42d985620b621a6c79908910d264dd8dbe868709fc665815d04790cc62028b3c865f1eec137430d861a2ca2196c5bb05a90cae55b89ec84bb020c12e432188c226bc4d4431793ce07ea104c31104110c566bb8ca90c1635040ec8d7f016e0b12112c58f0c9a0894301430d8cf221c2183c03515990bfe0c58069156a354a17dcb2b056a062c172896e857f350415f42ef8a422ee2151c6d305450b5e271831f19710b4e750852111550b461948aea858b237455042bf91ba22a215dcea108250ace2908bb8855714845dc426582ca09920f9c05505ca13bc0c58a87009207cc5b242a989de30e4527407780ee2ca2151c6c30e621a2a14bc7bd10021de447840778d8601da14ac2e717950a3e1478b2a8093062c024428f956a0b94447428d9d421484195428b916a185a144c337152909e66da862904ad09c63cc88c114c909be3be8d0884d314844bc426582ba33aa12ec2390882318c21e425b99360cca124c2b50491095e6da8d570511094e549839684930a845bb424783fe14aa122c96712c6268a11ac0190469090651f8a41045a35c202ec23900ba20c211ac0210fe22de444a40a98f9e02a2118c39d058508be287849a842f0b7440d41ff81c60b8c28441fb8e661a520ebc019003624ba0d3c17105ba17c41bc409381260b52022c4b1008900be258802e81d703ac595417b878a0b520b6c5f905ba05c413483e282d30d9c3dc416389aa27b20abc27f047105461e98aea828317cc681410f84ca32b207bc9db132103c620d8521035d03ae15a831481c70aa459540d787ee27b2066c1f113d9032619c814a8177035c59840b79952289c59440af96d20c642c040ad84da30c2054c7d10521020678681a680ef1cc431d400980122cb203ac28305f5012610282e50091) (ReplayFast.packedGroup 6 0x2e446c58f07165a0a7469788dd07fa239434c80050f8a1f1c56c869f14c62a7c0038e8d0f3236d41e286cd020a012413483130f760fac1c4877d006a0bbc1f18f170bb61ee43164005801612fc1a08b29001e09c44ed8863165a20f411489f30fb200145948229107a1f646b989f3165a0ffc25f8341119e233456c88bf1402337c5648b471ad6169c08e82bd02e6147425c8b5705aa13a426d8b0f0bca0302002ca63150629a454f8799066e155c082851d113e26bc4fc8027147600145718d8e80e3002c594800f1526231c4eb88a1184e30040bb83db149a1b8c1a080710d0a001448183d516a20c4c35c8105170227ca038c00f0016231c0bb8b2913ae0f6c6138d910aea30043718341155a2934127819110ee2cb41fb80710f8e208c5c080bf07be1ae417e805b072101c6007800b118e05dc59489d707b6309c6c8857518021b8c1a0851d049e06444508a93165a20f44f987d9020a0c4c1c8802707aa00145ca403b87a600ec4fb40499b1634bc46e8372801f003c005c0b100ee002c5958b2d165229745178049032a06044ed8a5e809302c4594800b16562cb417280eb00ee29740b3826b00922a4c0fa811302d609540a8404981622ca40058b2b165a28bc17280e301d601dc52e816704d6033c069861d0bb6062c15e8af500aa0124048817f05ee02545198433058612c4194830f064616cc58d811302320f1c13f842904c601c41bb81e5077d024600580b1165a2cac17280e3165228bc03b8a5d03162b641a88beb024229a2034c5951b420c7c18c811f0585012602a8b2b032e062c15e82e5080601a41ae8a87009214cc6b1852f051e2ad4219809105aa149c10182070c3a082205ace5303be14d478b80b4820f3c1c2908ea107422acc34c80b481632ca4058884f00ee09d40058b2b165a29dc1ab83f7020e04cc05888c719b504ce0ef805505ca0fdc2778b29105a187430880a30be6262c65089f5066207e4333832908fe25cc0fb82a30b2a366205ac2d3070d02c65958b2d057a0fdc00584ef032e20b430e80a30be611f40998331186a06d2005c0770016063c59480b114ba129456c89db165a059c1ed83f71246227c4f18b7b062611fc576400b816201dc2b38f071652257c65f8ca90c1603f43688d2f0016052c6db865307da1b744ed8b2b1a82062c46e896d0e42192c0328ec901ee2c6c71f8e8d155e02d403b80b10dba276c5948a5d15ea09d454988c7049e2f7454e8dc7135e248c4ad8241029e24041288af8816b394c47281391e2e163c11288ed02da320c29181aa81632cb459581870c523b24308861d0a423a84654860b197e2ca44af80fd0da2052c03b82751b6e3c1c0588cc3031e394c6a08e8d0c9602dc05a8b29109e0d5c45e8683028a34e205ace3f09fe1cfc63c8ab3035a194c5c88b1705a62b3c1f18f170bde163c16e88f90a361e9c10a8083053602d46d440b19e0e2cac0c386291d920fdc2908ea11952182c65f8b2912be03f4368814b1b6e34bc005865307da192c0d38e530f3a058c6978b2912be32fc6db8ca91a8223744b68187165618a47648f071d4236dc03b864b1652257c65f8ca90c1603f43688d2f0016052c32983ed034e1e742908e5304ea02c471f8b9107422acc1fb832105a62b3c1f18f170bde146c1358523039611f40d541639d1a31e455985f30bb6146c0c582dd04d6050c71f8b91162e0b4c56783e31e2e148c1aa8162835b182c07e86d111ba0e620d5c4d505a9069e59581870c52231c4ef84df09ee0dfc0c58120831f2ca442783570ee629dc13a89b515b60eb418685ab1032252a083c7731652213c0d581ad0cfe1ccc37f845d135e134c0478107147e2904283822d0ffe1564426418787ee20b20a7c8c709be2154539814f102d059e2528220825727b429184d481b7140c0ff85ef0a55032e0c7818707b90276595862910ea091a03bc0cb1652027459680f71656062c5948c4113760b7425f83ff12de0b2c03b82e114ea1f6c5e38811020e238c49d404788520594023825e81972cac59683070c2218740958167060e04ac53b84df1ca638fc6db8ca90c1635040ec88d30ca62e4432582190e7e1dcc2b38f071656027459686291d92362c5948cbf12be2c6c06d8e8d11ca04e40658f1682cf29dc26f8b2b05ba374c0c580550be6028c20c81510cd60b640e781c303a22bc40fb821f0b2a08720a8c4ef019e2ad4258831f02a22ea2095cb2b013a2cb418386290256059c7298a931142069c53c41679656027459683070256059c78b8629165209dc58d8e8c84ef36dc654860b1a5e04a446986531c7e2e443258219083a23742b38f0716562cb418386291d9204e447282771a82184a0d3c5f312ca21ba0b3c18b139504ae6db8ca90c1634bc09482191c7e234c329841d1656062c46e85671e0e027459683070c523b2432582dd1b162ca465f8b9d12be2c6c13b8e8d155e04ac72984df162215d46a0837317ea04e478b858f034e25c41aa837b02ce0ed428e412b9c7e36dc654860b1a5e04a44698653013a2ca45958b2d060e18a458d8e8d11ba2e7413b853112be32fc10c841d0ace3c1c764864b1b16239436683c504d22acc567818f02760d7c09583a9030e09bc60d8d4106e50e1e56783e2860f2cac16e80e2813b2cb4595818b013a0b740a142e1965226ec620886a8287)) (q (ReplayFast.packedGroup 6 0x1c842908ea10742159c71f87bb071a35041468ea9084203c4005409788420f8a007cd2f000a09b4654860b1aee0ce40618d8b197e2ca44af80fd112230c406483ed011a012436f8a030e421484750864b012a36d45db83a70742159c145805f1c7e3a342988bf5075e1b343be876b05a60a340d7800e812b023400285db0a220a7c6bb8d8b195232fc594895f01fa224413680490dbe280c3058339018630c4150804b010e394c5c68ec9042a0b7406483ed0e420fdc32581431c7e23940838f1711f23272048cf0701950236002826d1952182c6bb83390186362c65f8b2912be03f44488c311b6e2dbc59580490dbe2edc1d3864b00ca021c72989890d320b4c06483ed0e42148475083a11d922b3c21082dd0ace062c0a187bb071a3aa45558f070195021e4ef88c70bb614441bf824f09be2f7403ec191024101de677805b8b96016c171847080e317cc20c851b099603cc04f406f91a23332034caa505d6206c21484ef00aa28c40f88ccd0afe164c0f585c1053a04bc01d405f965226d44638c0102ee0ccc2a2405b86820502028cb29136a231c1c0838509be0dfc1fd8d5909e217cc0518c248093350405b4035995235040ec40278ade09945238ac4801f1084005c1a902760d7c78381b2800f2efc0d78242800b2ca4005800f000a1ef46a28027000e1e646a540079652003c0028a5d0016351456c802717d626bc00380550f7a08a40708af5107a0d5c596835b118a2c8453188351066242415e8a9110ae2ce46c4817315a61a844ac8a3500be187419e40278016003c002800700aa2ca43de8a5d1a8a2b6411480e115ea20f41ab8b2d068212fc05d84eb161a18cc6588799066e0b8c430845107c20414526889f06262d441ea80270b2a2a4c142865f146a15e452081e8804f227c534805113f2197c51d4007965229746a28ad91a320a5c14485af12462a2a002c00505d601540388e53195235040ec860b11a6362c32586d102963c1c2b3800b001e2cb459488dd0d0a3c5c01387c50f8e2b645f08d2f0c26161461e83ed0e7e00d4764834917d638fc4da8b911d1a04e4472827d032e20a40c58007023a24240b5843300d100d60078b2d07fe12fc1a0800b004e1f143e38ad9000a0bac59482710d3e00d43cc8191066e04146b9800106262d44214809700de029c130816b169100d6005800f000a01c401387c50f8e2b645968b2904e213ac1a082eb00aa298c532859503ea15d41e1816502d62f0c21480970be60b5c6598660804f2ca4005800f004e1e5c3cc8d4b0016009c0028b290d0a2cb441e80bb0d26002c3cb800f0f322934594883d06ae2cb443189db13e6216c6338ad9066e26bc42b80e1113e0a4c67e8a34804f00145968027159205cc5cf4027801e2cb4594800b161a0af400280bb107a20cc114868505d601541ab886313b627cc42d8dc115b226bc42b80e11212298c1498b3902e616542a68303146a081c1018329179e34742a04005801e2ca40028b1b1d1a3b2432580711ca632a46a081d90c16234c368814b016e32fc4af815907da1cfc00582711c7e2e444ed8d8b1e0e159c59688dd004e1f143e38ad91b82297c5f087991a5e021c53183fd11ca04e478b81710be215845de8d7a804f001400789db00162ca44f98d4300162ca441e87d9045235cc00789f311ba00d4594800b001e276c1ed87c50f2e2d1c2288ac902e6023416e8b2d0e26060c00284d31496192c1388e3f00e2394c6a080b7197e32a44af815917222c6c7468ec903b2182c46986d102960fb439f88631b163c1c41e83570ace237411480271e2e04e447283fd1a5e285c32887711b3900d632582711c7e01c47298d41016e32fc654895f02b22e440028b1b1d1a3b240ec860b11a61b440a583ed0e7e276c6c58f070ace2cb43468b470b4e04742288035032a0bdc3898ac902e6009c78b813911ca0ff46978a17093e11642da85f71aa500d60078b29000a2c6c7468ec90c9601c47298ca91a82076430588d30da2052c05b8cbf12be05641f6873f001609c471f8b9113b6362c7838567165a2b646e08a5f17c20cd469786e907fa1cac47280a50272096478b4027965217c46d18026800b2ca4005800f04e22cb41a084bf000a1e6457380870aea2f0c28e8c2c800b2ca4005800f04e238fc0388e531a8202dc65f8ca912be05645c8864b03b2182c46986d102960fb439f80050f8e1f1434f8e8d162e2b645f088dd1b1634bc1fe88e5078a3c1c366826907d62cb41ff84bf0682276c5c0810500020c4c5a883cd006a1ee40a44035806a0b746da80490f761df417783e31e2e17c4196808919c100d61a08b51165a35cc02d4005800a16540078b2d07fe12fc1a08b29001609c441e87d90452320c6b9803505e61e645738a1f0d1a2d1c2d38575054a0af422884b90a3a0ac41fc82d50712087c03e830f073e17b40fe40359652002c00784bf165a0ffc0028035045220f43ec8595068209c403b8195011a1e5c64d8ac90222280469a857502e60a9425c8b57073e06fc1c540779652002c007827113b612fc59683ff000a00d44578be1045220f43ec8d7313e60d04082831300b62d4201acb29068220f459688cf119a296c50085a7188d001625f83410c9601c47298ca91a82076430588d30da2052c05b8cbf1652257c0ac83ed0e7e002c00782711c7e) (ReplayFast.packedGroup 6 0xbc10b8b2a805f00bc20c84b0805f17cc0058055154a10a4666800b004e330c5958777154a10a4198805505d6028c277841903e2146c5758151185a03cc0224027808e00141368ca90c1635dc19c80c31b1634bc094889118620144729802f1652009c2cb8e3f17223b2432580c907da1e74005856711a22fac15f8685136a280c78b8e8d11ca3c1c09c4047965a17cc0288047165a002c1398069173d009e0288005165a176c00582eb098a13ac1a0805b02ca05742b781f5021e009c2f682d080b701441a0800b09d603540028401097e015459685db18960bac21483c3123e2d440e9830f0f3e335c1614051808e2cb42ed802f00160bac54988c713ae093c26f88a107ee017c60081770322356401386e307b60caa023cb2d0016011c5968b2b00160bac0718065005e062c46384df00a204845f5404785d6206c05185f30832016a017c00b05d62cb42f9881b154a00bc53b806e805f00141368ca90c1635dc19c80c31b162cb401a88911862002c175881b0be62a941f38b9f04e6106402380a31a5e23740388ec9159e0b4c0178b2d00160fdc175881b0be6137c1458575045500be729802f00b6015427780af1b6a01a45c4803b16de12c45c682150d32350408580ec808f002c175804714ee2cb42f9881b154a01be6618055085200bc5958d1f00de0a72017c2eb103617ec05185f30832262c1548151005d011e002800b10da3c5c05185211d420bac1368ca90c1635dc19c80c31b16032469788dd0252224461883ed008e3b2459685db0be610641398b9f1036312c1f38077165a0fdc00582eb103617cc26f828b0aea08aa03bce530f3a016c02a84ef015e01a45c4803b096217ec10a8d41057e36d408580ed12ba280c3b183a7001e0e3434c86f304d20e9202dcb2b02a203aa023c00b00e22cb2005c00b1659003e75085210c960e82005c00b001e00146bb8ca91b1632fc594895f00921b7c136860b0672030c07e8891186203241f682711c7e10745018aaf008e2ab472988e500b6192c34c8b2916363a343668269028e3b245678421000a29dc3c88cef155a09b403b8bb71b6a355c04082b50bb6100c67f83b7037a2a3a040cf1707c501de325869916522c6c74686cd04d2051c7648acf084209c42b387bb04de017678380ca80b72ca40078047155a29dc3c88cef1086176c1ff805a808f2ca4002800f001609c471f826d1952182c6bb83390186362c65f895f01fa224461880490dbe280c55780c907da10743258d2f11ba011c7648b1b06423a340408269159e01742108521073501760058b29008e2c6c7468ec91a5e00146bb8ca91b1632fc4af800f00921b7c138826d0ace0f8c78b805d0be205c4310858f0806176c6da82571aae0b7413582bd03160edc30e8d6f080a020c12e8093087e132418d83bd0412349403b405d80ba3c1c0654081841a350436440778ae20c0202ec0fd1122280c71f8bb7041a0ebc13740479a5e2ca4002800f001609c471f826d1952182c6bb83390186362c65f895f01fa224461880490dbe280c55780c907da10743258279176e2fd434c8f07008e3c5c1d7838d04d201dc5948005001e002c1388e3f04da32a43058d770672030c6c58cbf12be03f44488c3100921b7c5018aaf0c9609e45db8bf50d3234bc1d7838d04d2350446e808116520014007800b04e238fc1368ca90c1635dc19c80c31b1632fc4af80fd112230c402486df14062abc3258bb717ea1a64697805f1d1a0ebc106805c8103394c3bf82b280ef0f8c0a383ea80bb1df413482aa808f13141a085db189621d42f885c90806163c30d84b70952148c296805d04ca011c0e983ca801f00141368ca90c1635dc19c80c31b1632fc594895f01fa22446188db716de012436f8bb7074e192c005806516363a3458b83491c7e083413480c907da1c841e28ec9159e10845958ec90ace021c19780908017192c0028ca90c1635dc19c80c3019209b46c58cbf1652257c07e889118620fb475085f30a42023402486df14061c8404a8db5176e0e9c1d0800b0a36003c0748a7701ce2ab468f87911c7e1eec17188d119de0c845fa838d18a20b4c1468c2d084213541d285231e2d003e00285f30a36002c764826d1952182c6bb83390186362c65f8b2912be03f44488c3101920fb404680490dbe280c39085211d42192c04a8db5176e0e9c1d082350ace003c69780050be6146c0058ec904da32a43058d770672030c6c58cbf1652257c07e8891186203241f6808d00921b7c50187210a423a8432580951b6a2edc1d383a1046a0fdc54988c713be2c44145805f0ab638fc7468cf906422fd41d786cd04de0cb416982bb051a020478b84210485003e72989890d320b4c5678421074a3c5c19385231e0e135413280cb05aa2aac0e28ea913220e8a005c08d07ee176c594800b14ee2ab43c8884300ed002e00285db0a2212dc10a85f3046a0344107826d1952182c6bb83390186362c65f8b2912be03f44488c3101920fb402486df14061c842908ea10c9602546da8bb7074e0e846978487001e394c4c4869905a6002c6a6891f1a8206442a6876300a60e34316828d1e2e025a005c00504da32a43058d770672030c6c58cbf1652257c07e88911862012436f8a03012a36d45db83a70c96003c72989890d320b4c69785f3046a034410780c907da)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1fb804b1ca6077c325805509de3c5c0f8804f1b6a06843298d410e7e184c0378b8d001e01940028d77195234bc0948007005a2d8c025804f1b6a23746a0861300de192c729860b0672068439f88d90ca62e340ef8f1700e2001c02a800516c6131403b84f9123e33340cf8cca80ef00b400580070096015427781df0a9e000c00c83d3178633c466685750652366454f88cf119a266c4a8812d0ac901c6764825b1c7e239408340659d1a27b429a8c5105a63c1c48f83eb1c7e2394366828d07c5013e02a84ef03e20fdc15a82e503160af42fd82a1032e341430e8343078e0c7c0388d5280970fdc0058b631526231c5908a9f03221f5c0258a2f00ca01da025c04f093e364453988c702ee2c846008a931652002c4da87cd0666139c4d4833712a22dac4ee89cf0d7a19a402580a50a0e29fc235404f93da1d7c18e83110c62013c4d0402d805a00140038b2d09de01540f88b2b05ca17ec0cb85db057a038c1fb861d19962bac18f82c300e301ec624402d800a2cac00388c700e200b40c584df051615d46ac8b2d0bb628bc1fb8bd317d60b54269898c805b01c47468ca90c1600146bb83391a5e04a446c8db70ca6068459580071d4217ec29088dd051638fc20e82fb18f23b2403b8d410c2601bc29882d3159e108403e8f17005901f60f983f505fd01de277818b09be3564463800b0bb60fdc0908b6b13da013c4d040719656001c59680bb165226d45ee406f8ad2343a034cb2900162a9c4da8b2d01c6184430e80690f2a1e343d287a9145a157456c4069800a2ca40058aa7056a29dc0c58a6719de33340fb83cf037a2c3c2ea8afc80bf08bc02f40659652231c60081771105017e06a850f03c208c449740479652002c48a86c1069a2a4c57a8a6714c6232c1488047072d012e595885910721a4a023c77b13f5001e596804b000e3c5c2c785db008e0fdc6e18c510255012e0258b29000e3c5c0058b1b03c60ecc06c405183223562025cb2d000a001c78b800b0bde0c9c2c7804718a2012c0038f170b1e011c6288005056a17bc2ed8dc30d22148c03181aa80972cac42f85db07ee1a4424f80a50d5a31740bd8089006208e2003cb2d0096002c59480f50096001c654860b000a35dc19c8cbf1652257c07e88d90ace03246db865306e201447648b1b13b63a3418a87211322330c71f8e53155e23943258f07027101661898b8a80a32cac025800700a2176c56184bf0bb6342c2338465198633c2028c2ed165226d42d5800b03c62cac31482f104160b8c071404b965a001c6548b2912be32fc0028d771a5e0164305833901fa23642b380c900963b2458d8e8d00a2165c71f871900b6394c325873f0a961b3c47283b917223c1c09c4051800e2ca40258b1b1d1a3b240028ca90c1635dc19c8cbf12be03f446c856701922cac6db865306e2152c39080f71c7e2abc0288e530c962394783813880b72a4c2c3405196522c6c5ee84df00fa093a025cb29000e016c02580510016217c1ff84bf0bb6138c02f862900160a64594405f9a160cac214892f009a33345654051800e016c02f800b16520a64028405f87fe12fc5c2405b8096001c00284c50bb62cac3148ac301c60b9c66584e308ce2baa028cb290016217c1ff84bf0bb61b7419589db1a32317439c803a8097001c1ff85db1652002c36e8af51526279c0258051178a2c0c02b8739097e00ec1954051862e0272025c8771651001e5968ca90c1600146bb8339197e2ca44af80fd11b2002c00380f51b6e194c18a80c906e21c842908ea10c96330c7298b8d07420144002800711ba2ca40058ca90c1635dc19c8cbf12be03f446c80f51b6e194c18a8cc31ca62e3406483710e42192c02d8b2900162a9c02584ae80b73b2415c810680a33a3429a82d300a23b24567842107c50146594800b154e012c25740078a42192c7508ca90c1600146bb8339197e2ca44af80fd11b2032469780471ca601440328e8d00b636d432983710a9600bc126879d0a6a1b3463c82d3051a10841d280651d1a011c7298b29195234bc0028cbf12be016c6da854b0c1635dc19c80fd11b2194c29a82d31d42148406483710f3a31e4325802f0d9a0a342108ea9049a138c02f8f070ed6001a02dc0651d1a01440238e5319522ca44af8cbf000a35dc69780590a423a84305833901fa2364064805b1d92152c36783b907da1e7429a8c7905a62b3c21083e280cb192c0238e531952182c0028d77067232fc594895f01fa2364064805100ca096c71f87190e7e3b2469780590a961b3c47283b9171a041a032c051008e394c5948ca91a5e0014290864b1d42182c6bb8339197e257c07e88d90192138c02d8db50ca60dc42a5802f0f3a2e341ce869905a6093402f838d051a10841f1405f8f76247c628854e80b70a840254051808e394c5948ca91a5e001465f895f1b6e152c3058d77067203f446c8653171a03241b8879d0c96014476481071652257c65f8005195209344c4405197822caa023c3f70bb62ca454988c700a230045418537008d01461fb85db008a011e58884df051615d467c8bc313d901165958b290016277c0fd88c715260dfc28185fd01b500be5948ca91a5e001465f895f0a9609344c4402799f227b2005cb2d004e29dc005802f155a347c3c888d119de0bac27785f318a500be0058b2b0662) (ReplayFast.packedGroup 6 0x79c25884330f722f4c1888361196900be0168e8d000e36d4654860b000a35dc19c8b2b006a068446c865300063504594800b154e34bc30988dd00de1c84007864b06820d14764805b0b2e394c71f8b8d0a6a23940a386cd04d22b3c210802f1e2e06e201dc0051aee001c59580351b6a35046548b2900162a9c697861311ba01bc305833911b2194c0168e8d001e016c72985350c96165c71f88e50d9a09a40d08721171a051c7648acf08420f8a017c5db0a1e088a016cb29001e000c46889b506822faa003c0270176001c00188d1001e32343ca878d149a276c4ce400780062344002818b004e02ec0078beb0bb60cfc1bc802d07ee001c102875e805b003c59489b5004e000c46880bb17d5003e0138b29001600bc5538b2b000600140168e531b6a32a43058d77067200d446c86531a5e350430988dd00de00ec746853505a606843908b8d001e0d047648acf084202d201dc0050006009c594800b005e2a9c595802d06823b240ef8f171b6a32a43058d77067200d446c86531a5e350430988dd00de394c5c6864b03421c8412d8e3f11ca041a016c02d009500be01d8027000a17ec1fb85db0006234415a82bd17a60cfc258819302b62bbc017803f160e16546d08ce5063202ca01fcaef0ff229ec01f80dd06c20d9c2b88cf2805f0ba430e802e807f075401f836306d2084a01dc3f7004e13bc00282b50bb617ec00184b102b608dc21a89f4805f0fbc1508d04804f000c1a0802f004e276c0028b2911a2002c5f5899d124e248c401803b0bb60fdc5e982bd031609ac1a088d100bd00ee5958d19066e1bb41ad402f804e276c594800311a222ba013cea11952182c0028d7706722ca44af8cbf01fa2364001800b0ace032429080271ca6192c1a08ec9008a3a3401d80f50a960e0c05683ed0f3a14d463c82d3159e10840178b290016001407a83f70006176c5e9834111a20af4027818b00bd00be6da802f0d9a3aa4555805c80773a8429080451d1a009c3258e5319522ca44af8cbf01fa182c0028d77067236dc0d0873f18f223643298b2b03160ad415e803b07ee000c2ed8bd306823b2446885670092011c162853505a62b3c210809115563aa436688e51c7e0d941b7836d06d61ee451484b080bf011c0034045800a000c1a08b29001609d446889b5008a2fa41928765122e250449b893d1286274419b8735181e299440b8ae514821a844058be315dd0116013864b1ca632a4594895f197e03f430580051aee0ce46db81a10e7e23643298b2b03160ad44da800306823b2446e85211d4223442b380490eca267c16282b9122e250449e8b8d0d32200c00782d31a5e2b3c126842101222aac754838d0f7629d44c288e8804f0fdc2ed804500ca017c5908191004d019602283f70bb62cac01d818b004f137c5888d59004d011600188d1165226d4022817718020d2a003c007186a12c2023c5db040e0814101879f0ebe33e44d084c9187632da003c5db010634b43eb836102d1000e5968003005a000c023800b009e00142ed806513b61b740038f17080601a411240079952182c0028d77067200d446c804f1b6a194c680800b165235045538d2f0c2601bc1388e3f05323a34298895f197e2574106826918fa006c18281a10e42026400387bb0efa0bbc21083e280cb000c023800b009e00140328191152e1692032c0651e2e32a430580051aee0ce4023803511b2000c0278db50ca634040058b291a822a9c697861300de257c65f895d074e057400f80230f3e192c02f8e53005e1a6416981a10e42003c42f85db14f62eec16482c1181e207c3cc87d112a201c4023879715b21e64001805f05fa2ca4005885f136a28b41998c2110f21cbc3f483290dfe16bc57582f1079e0f441138c3b12561392038ce8d0d9a0a3421083e280d305240c88083152e263a032c00311da148c132405f85fa2ca4005885f15262c844ef80b903222d040f38225064e17bc1dd8b82809f2ca400580f504d5011e001803b800a3304595402d8046006c01640078016217c5948a93178a094c003858f03223222016c2eb0be6028c63b400794c602a429f4003965a0014594800b00062a9c2ed800705ca29dc15a818b057a0154016879101d20a8467782ad03ee18740e481c70686087a016c007000a000c594800b154e0b9402a82b50316176c53b802d00761804098891f19de2f0c3d287a9039a2e3c22e402d800e2ca40058003154e0b946618055145e176c1fb84ef00d20332001cb2d165200b4003806500aa013c02f8597008e0f4c5e184ef0aea000c0058b2903ae0f1c1e183290b2a33bc6cc8a9f1a361e5c3cc88bf0d6a25440e04047800e13bc027800700aa07c40238b6301ad017e0278047000e01540028b6309d60ffc5e984290786247c00384eb00aa013c002800b005a2d8c02383ff17a610a41e1859500be33c41948bc900ca2ca40e982d500062f0c3ed85751ad62a7c68d8799117e254435a8a48809f011c0328005005a2d8c54988c707ee309c02d8a9f097e2f0c28e8bd305a9011e594802d0016001403289150c0a303c6a68047136a001c218890f00aa2bd45b181f103be013c1ad807100ee12fc1fb849f05aa0224223830f0f0a027a03bcd6508562734122877b13b2211a038cb3b18a1019646e8005005a2d8c654860b1aee0ce4697812911b2)) (q (ReplayFast.packedGroup 6 0x23440018029165a02fc647895110be1eb40538045006601e40488003007a01cc0278003007a15d4035838f0626000c4c280b280e70e2c31b84a30b9a133421d82c3161e03943a9404581220214010801f007a0b1c1e883cf04fe027c2ea8045005a2c3c03a406b89a2000a02cc8cf119a2344027800300522cb40358059016e000a02cc05900fe1684018c003007a10a416a803118a101ae46888cf00061e5c0c880b700060b1c04a803d00221e7c16a87170cca3142034c003007a007401184d117a90166001803d00b231441e9803080b3000c01e804f058e0b54135815d191e1e8c04e8c2d0ae2329c16d80688063151c10f400780522cb400188d1016a0014263803d058e016417c885f00620c4c4f787db000e0302018c003165a102402c816f009e021401488d1016a13142638005058e00445a880ef079e028c03581bb047e01cc01882990ff5028e0148003098e013c5eb88d101de2d4459680b500b2217c04282f906b200f416380110146013c26284e3032205240db8b4b063e0d4c11f8a51077e09fc2d681ed1a21028e53d871702be056c44083f105861f6c1a980bb0146233c4cc8281072d001e00888cd119e12dc4a8800702010306204800511a2000c55c88cd119e26646478d33046502ee262861b0b5a055a02cc029165a000c46880b50e9a131c002803d058e1e7c42f88d1119a233c4a88c8f0f5a00d402c8716816b02fc2718003098e102c01e82c70e9a02742148cf105aa0e2c1c7831f0aea0c4c0a48c8a813b025440d814903da07bc5d7409b80060b1c04a815d0322011c5324029965a00a402789d3000500a60148195030a06040008003017601261ac8c32805335340248011013601240c88791013a0a2c0018359009e0b1c0088b2d02fa0bd40c189510dae246c13d89c307b2247c01e8125016a1024001835902b622dc01440b5815e077410085db0986274c0cd8bb1116e0dd4694409b93862cb405f809d00222cb420481910f220a2c0018359058e22f448d891f007a0d0401480b50f41017634c815480930cdc45e8a7514c900a6271804f0022000c20585f3058625d418f809b00522bac5b38049024e09946538a4700b902fe2f982348177004456c8b9a8167176c614409d8022246c246409582ba2022038c3d318d90046038801114ea22f40594071965a021c2ed8003058e022c2d08b0b016d01be68d833680d7178c2f5403583221e440ee402d98d604dc022401180222cb2013c4d1007a348c04a82c70b3a009c5e1821f0afa00d449940278ae228e2008c003012a00440ae84a08023000c04a89d30022009c163806b00de00b2035cb2b0abe166c25e82e3012a176c163803d0116134400889d30b360424035807d012210a46a98033080a17444e28071014a046c09a85430e52015c14184f10afe114c1e0406f8006025404582c709a2176c1fb806f020601c401382d50f3e025400182c70ece00f4036813f01be02742b985cd178623445f0409d813a2cdc2bf8c82813b164c0bc8ade804f062c0c6818903222cb4219809500060b1c0458b2b165a176c4c784d100de040c16a802714ce35d401d402d813a2cb2013c0870bb6000c04583f70b2a2a4c163898f01762f847838567040a01343728019012e021c6bb833b11b234bc46e8d411ca61484001808b1d1a36a4268842918a200b44c0834106c232fc1b28ec919761f5c58e8e3f009636d40c8856904fa194c557853111ca0e6c3668139156625e478b8acf064e032c6dc844f004d02ee00188d117a605d205cc0b7165a021c2be82c70ecd02d659680b50f220b1c0c880bb183e13c418c80b881770f3401e80bb0ae215cc05f808701f20c2c62a811501720c944d48053095613a426d89b50eea2ccc161815b047a175458f40bf96a2134c263899e816b0c6405c84f1093a307c05a803d0c8102ee1e686370c82315449a40b9879a0f2205bcb2d09a2022c2ed8076816b15d453240b394ca344c53440b197221c844728106815f0b1c10286728153002c06385d080ef008c6524017818a1742008c011002e01da053c61d0b260a52032c01300c9002615b80090cf500ae004802a80b7016c001409390be024a051c8970015027e0048abe813b0fdc416409980121b12046c21f011a0e3a04bcd41009e35dc1a740098012002a04ac0090015024e17188948123184426b4089908a20dc044408d86262fc2044c2af082d01be037844081030f4c1e68080805f031401740878012002a041c0570e3902062be82c709822c2203ec1090e7203fa03dc2b7152d011e53b804680ef10cc25640698bb2175403440718bbe08ec0a9844080df045c489406989ba13b2032c01515fd017e0048ae90d8901762da821a80b72f8453285750f25001610880030c520012027c009001500ee2ba8a7514ee00f401d404b9c7e192c021873e80932bac0148a56805700ac59f82d4808f0b1c2ba803d0f45011659b8b0f0ae2173201fc0010e3900ee1c5842902ba26fc0d8823e806b022c16685e1047500be208857a805b048c01c83d31325009e75085211885003e4bc864302c1002e00186b0800f2cac0ed83370fd9001616e82490331000e5968003004e00140c88b21068200ec0ef8f16800b00b400188d1000a001c594800b154e176c0078027005e12cc5f584d3068a015401d8f170a1e) (ReplayFast.packedGroup 5 0x268a009c4f100e22f92007cb2f022a3154041400d800e00440018595001a12c46ba82f70f221e64521836306c2128a006c029000600f41638595003200442688d23001e00343cf895512ae299c4c28034801f165400d8019002200a40068d1b14ce1e5c3cc833706660b7a006c003007a15d402387690715001e043801900060bd403f8007098e0d04163803b001a16540378a66801b00840018007165a01fc06382c7002a0034009800f003a006c00184c7007a042405283410032217c086807d09c62c0c396899900ae026c32b40218f223234003801b165a00143c888cd119e323a00fca770a522b6468f4007965a004400388cd122e2a24192832909e2276c2124007800e2cb40108cbf00060b1c01e82f50022007c56c832509e2276c0118003058e00f41508438804736d401185ef064e018421c402380222b6419289db010e35dc3f283391d9200743258e5300063c5c0148d411c7e088446e83b1008634bc46c8b1d0ca615a468780b0803f0bd419b801b165a000c0bf802f191d001e17a8011136a007c5968087004232fc6a083b11aee237400d80f51a5e2c742b487e5067223640568003005238fc021801d1ca6004458d800d002610ec42f807f1d920bd43258019066e001c56c82cf1b3e298c532809b0b2a15d4011805701f60c6419380371e2e09f4058401f8022065400f402380060cd437b86eb06b61cb40528016800f000c3e78b2302be092c02385b5000e2992010c003017a2cb200ec01119b2000c2638635007a00744638019002200a454987cd01362a7c43482d509460bd41a3401d9b220144590401b8032000c00d84290052008400e8039009a008c102806d16c20644689813d1ab21534534859311a2009a011c01b00920044010801d0046234402283248047004466c8029003200c200dc0030036012c596808704ce008c2f98093042e192416587668093012405c80028097000c3c882c703220252024c0290682000c263803907a60e2c2ba84df009a000c2718ccd078e0a7418f804902b60624057404591a22cb42f980870022000c26883f714ca2f5c4ed842f0942056c34b89fe8043006400180b705a9006600c80b90005007e0c08b98801f105405482c2800f23440278003007a0b1c5968011000e233c02c801f0042243414380bf008a1e5c0c888bf0666076c16f8cab153632fc0078db51aae029c0488b3f0c461754016400f809e000c0148f071d9200447298e3f012e35dc19d88d91a5e350430988dd0ad202b45c8864b0096152c472805d15661a643678b2d176e1eec1ca800f159e0f8c78b83270b1e176c4a9808113e1011602c88cf119a))) (q (q (ReplayFast.packedGroup 4 0x33bc219801509a2022c2ed806700ee314416a4015802e25cc1878309192e313a007cb2b0006026400388bd11a2176c045809f0c22187413f803309a2002415b800f15b20bdc31c814d007a2d4410f8d23061e07342cd802d0211004e2ba803d0715003e0018033010e176c17a804119aa0b0a003cb2b0316001c00184d1056e004404385db0aea29dc5eb837d0f260c44187841f0f3e2bec0318016801b001400888c713be0c92003cb2b000602640af8011000a24fc02f899e800b001459586b100032cb400087910006006c00f807b053a2a443e880111236194453b885f12161dbc4198005011229045728ad1011e0fc4507894f128e3022000c00d000e007400d801900021e5c3cc804b001e2cb404389d30005003e2588013004e00ba000c003007a0b1c006801d00360064008800105ee0624251815b012a15d4057802900b610a416a8ae711a223340078333002600545a84001801a001c00e801909620084001815d008e00044678a648003001c00182c7012a0524000826b191e006a010c4290026008401188bd1462014c03482c280472cb400e8007001a12c40118011064a12c40018359072610541618549061100be00c801d08520034518402780ae014c02a803f0585008e18584070229008662882d4802b004400184c7136e) (ReplayFast.packedGroup 3 0xa9c00388d1001a176c045809f0c22187413f8033013202ac219859101e60b0c0508016800b003c5958003056e004400982a7000e176c045809f0c22187413f80990156176c045809f006610cc00b8067117a234426880770132057c2688009056e001404585db00560b5456e80391282023200acafb01ca25845d8401380660264055843302be134400482b7000a021c2ed80c5004a166c07280f3192e2f5c214893f002624f44a08a06802726942c889a2801f176c35385db0006022c595809f0c22187413f84d1000e234445e8013000e22f4468800d1656000c01980870bb6022c04f84d100120adc00781a5033a)) (q (ReplayFast.packedGroup 1 0xe00580031656068c31385db006601941fb8ad48007176c59580030116026400484d1001e02ac00388d1117a0054002800f1656000c15b80110026) (ReplayFast.packedGroup 0 0x2cb400186b10001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40408a40800000000004000840000000000001000a0a00000a4a00000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40408a40800000000004000840000000000001000a0a00000a4a00000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40408a40800000000004000840000000000001000a0a00000a4a00000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 47, 50, 53, 55, 77, 79, 85, 87, 100, 154, 159, 174, 219, 226, 229, 231, 235, 242, 250] 0x40408a40800000000004000840000000000001000a0a00000a4a00000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j17.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j19.mp hpred)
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
