import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1662ac51883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e2344678c9)) (.fork (leaf 0xee19c2b837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11d80a)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xcd593242)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635469893)) (.fork (leaf 0x2022043f841) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x11f88e)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e31c4784f)) (.fork (leaf 0xea1cc32855) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc78881)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xb5563234)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e821) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xd4da2246)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1181c7)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13625c49883) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466891)) (.fork (leaf 0x1021f42e83d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac5388f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744d895) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11e88c)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe618c29833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb155b2b4)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3646b897)) (.fork (leaf 0x15a2744688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xba15426845)) (.fork (leaf 0x1822c456891) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd159b244)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 9 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13583a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x18624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120890)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1dc39857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x87)) (.fork (leaf 0x1da2b45282d) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb956b236)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x132834))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124898)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e43a869) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5388f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61d439833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x117197) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1d239c728e3)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xea15429815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcf597242)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1722dc53837) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c698c3)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c460881)) (.fork (leaf 0x1da2b45582d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2744d81b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11b806)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23646a899)) (.fork (leaf 0x19e27c4888f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2cc51833) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c22844f891) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xd5da4246)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x19222424809)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422744a88d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc3d802fe)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d439865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb355f2bc)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4e899) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xd2d9e33a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1021c43786d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1de39c678c7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235462895)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4d897) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1cc2b837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239452865)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbc5712e0)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224447889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1c22844e821) (leaf 0x141852))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e638c69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f637c6d89b)) (.fork (leaf 0x16228448889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d452895) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234467891)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a23344684d)) (.fork (leaf 0xea1cc29833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15623445883) (leaf 0x130830))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xce595242)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d236464889)) (.fork (leaf 0x1de1bc35867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1722dc53897) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x2022043c861) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc6d8623e)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f478881)) (.fork (leaf 0x17a2b45582d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x138840))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb6565234)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2444788b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c22844f899) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xd55a3246)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233448851)) (.fork (leaf 0x1021fc3785f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc578ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x128649276))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1722644a889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb255d2b8)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee35c63857)) (.fork (leaf 0x19a2b44688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbe15c27847)) (.fork (leaf 0x1622b448831) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xd1d9c336)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b633c6588b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x16e2644b893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e636c69893)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13065927a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xca58d240)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xee1cc33837) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a472865)) (.fork (leaf 0x1762744d81b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd619431823) (leaf 0xba56d236)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227448821) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c63847)) (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d452895) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4a88d) (leaf 0x126645274))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc157b2f4)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1822e45b899) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x122894)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc4b837) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c69893)) (.fork (leaf 0x18622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d84a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc8589310)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21dc33857) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x85)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39471865)) (.fork (leaf 0x1b62744d893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb8569236)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c22844e899) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd65a5348)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc3382f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2644a893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f879) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc4d82302)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb4561234)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f89d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x123896)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346288d)) (.fork (leaf 0x1021c437851) (leaf 0x128820))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1a233c668cb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3544a855)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xda19416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4b81f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x121812)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1dc33837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbd5732e4)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63cc71873)) (.fork (leaf 0x16629451883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12581a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c62ac51883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c64851)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc5588f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c71867)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c457891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcdd94242)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2e45b837) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635469853)) (.fork (leaf 0x2022043e879) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c72869)) (.fork (leaf 0x13a2544681d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc658523e)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21d432855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb5d64234)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x15e2444788b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1b23542c855)) (.fork (leaf 0x1762d459893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1822844f899) (leaf 0x140850))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xd4da2342)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 10 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16625c49883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e234466891)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2744d88d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61cc31833) (leaf 0x129822))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422644a889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb1d5c2b6)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be35c69897)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c456891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1de39c678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xd1d9c244)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e2644b893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x18628c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc9d8c240)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1cc33857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x4f01e)) (.fork (leaf 0x1da2f45682d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x139842))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb9d6c236)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd7da8248)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e434859) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x17e2c45788f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1422744d895) (leaf 0x125e44274))) (.fork (.fork (leaf 0xea19431825) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c457831) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x122814)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x14622c41803) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc7d8830e)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21dc39857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x1622b45282d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da394718a5)) (.fork (leaf 0x1762744d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb7d68236)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62d459893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844e899) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xd5da4346)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3384f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13a2644a893) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x17e6f55e8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2022043f87d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd219422825) (leaf 0xc4581300)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3446784f)) (.fork (leaf 0xf21d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11a804)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x123816)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da344668c5)) (.fork (leaf 0x1021c437869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b23544a855)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1be2844f897) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xcbd9031e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1dc33857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x6a054)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da39452865)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbcd722e2)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec59893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xd9dac248)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e31c61847)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0x133836))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43b859) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2c4578a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xd219431845) (leaf 0xbfd782ee)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3346288d)) (.fork (leaf 0x1e61d439853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c6789f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19623445883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3345686d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xced96242)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2744c895) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635469893)) (.fork (leaf 0x20220438861) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744681d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758723e)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023e478881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb6d66234)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x106605408))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f891) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x102169) (leaf 0xd55a3344)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 10 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2a452825) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16626c49883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744d81d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xc357f2fc)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22644a889) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb2d5e2ba)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15a2744888d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xd259d338)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b633c6584b)) (.fork (leaf 0x10116f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c69853)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc56891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xcad8e240)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x5a034)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x1b62744d81b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbbd702de)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59833) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd8daa248)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13625449883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233464851)) (.fork (leaf 0x102a03) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744d895) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11e80c)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762b4558a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd0d9a244)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746689d)) (.fork (leaf 0x16a2744a815) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2e45b837) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120810)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc2b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7)) (.fork (leaf 0x15a2944682d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1762744d88b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb8d6a236)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc59893) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124818)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2e45b897) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043f861) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422744a81d) (leaf 0x13c848))) (.fork (.fork (leaf 0xda19422825) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb4d62234)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744680d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2d459833) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xd45a1246)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c434831) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2844f81f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x121892)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbdd742e6)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63746d85b)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ea2d459895) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c629451883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12589a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x159c18bc94712290bee0788139030d0be63528b230d4d0bde43b887915110bd61d68ad3075d0bce4348b3d10cd0bc60f08a7885370a6c53d41dd83ba29e2177c8b50dea15b428c42ed878e2b5c1e442df915624fc48d42cf9166060a166c1a50919079e0f38a7885930ea41d8805307a2061214bc265052d0b0e21184250d490afe51e8732857b0c4c15bc30f03090ad65248a19138a2962157c753053d0a865078b4714150a7e43d8875030d0a761b584568533237414c429b82ba231414cc8df030d0a5e1308180852b11d423b87388527047c090818485230b0c160818082bb29ec460815d11890a3e15982af03010a3679f8f4e83ff07fc6bf428983fe35f2143c1ff1af50a160ff8d7884e307fc6bb41c18382323a134c1c11919097e0e08c8a84b7070464442598382321a0e2c1c5190109560e28c7e84a7071463e4251838a31ea127c1c518f107260e48c5e849b072462e424b8392316a121c1c918b108fe0e48c56847b002c627422d83da2fe2114c1ed17ed089e0f68bf4844b07b45f94223814e2f4a0e9c1d3178508860e98bc083ab07545da41f983aa2eca0e3cba503f2071c5cb421d83f22e4a10dca71101d08664898b41122d085e50f852d0e35085612e83f6842322ac49f8910841f1abc57f86ac8413160452a8788840b0af40c0420183161494450851883ff35cc0008d7483eb1d043a187450e8e061c4488893151100a653981110052045a0f1c18b113e22dc53d807d00f107465e58bcd039f14bc53b41c998a6063462a41c598ea18c463b41c398c22afc63141c19906065464240cd8aea033453c4101987e30f455c8c1281ef309c07b8c288017002c61c8c27185206fc00581cd03da30e40808be917f2302c00581ed014e30e40808c3b183e30846098c0717ee07fc5f241bf97fa2adc5ff41019852309c5ed8aab17b9002e100810103da2fec0e68bed03c62f640e98bc9038607040e281c9039e06fc0058f4d1e962d62005c00b16cd06fe0df8b74839f073c5bf41c983922e320e2c1c5173907060e08bac838707445dd410183da073405381d303aa303c6088bfd17fe2fe45f48beb17b62f745ea8bc3176a04040e381c3172a2e5c5c88b8501522e0a080cba5173e2e8408081f4840307b40e680a71846309460981fb18162fe45f581ff97a62f2c5528bcc83f7304c5fe8ab317fd07e60fc8b8103122e0a0fcc1c3170907d62e08a7283db2fbc0c78bf0839b029c0f18bd6814f07b40fa81cd038e070c5d38ba917422e545cb8b91170a029c5c141f583aa2eda0f6c1d31789078e0f181d503a22ee20f1c1d3178d07565d780031761074e5de818b177d07460e081cd175507060e281c1173507160e481c5171507260e781c916f9073e0e781d11e963d245ab41d180162d920e7c1bf16e507360e081c7173107060e281c1171107160e481c516f507260e481cd1e923d1c5aa41cd80162d8a0e4c1bf16e1071e0e081c3170d07060e281c116f107160e281c71e8e3d145a941c780162d820e2c1bf16dd070e0e08b77038607147a18f41169d07160058b5c838706fc5b541c18382070c7a28f4316a1070e0058b5e83832db40dfca6f16d1002e5358b5a80130024579800a837b0024578800a834b0024577800a833b0024576800a83330024572800a800f0024567800a800b001454c8006832b001454b8006831f001454a8006800700145498006800300045488002831b00045478002831700045468002831300045458002830f29c45368a84830b29bc5358a82830729b45388a80830329ac5378a7e82ff002c534800882fb002c533800882e3002c532800882db002c530800882d7296c005416994ae002a0b3c957001505964a9800a82c72084003415d903a001a0adc81b000d054e40b800682a32054003414b9026001a0a3c7dd000505063ed8002827f1f4c001413d8c8a001a09dc641000d04e631e8006825718ec00341298c72001a093c637000d047631a8006821718cc00341098bfe000a082c55d000d03e62ad800681e3156400340ef8aae001a076c555000d03ae2a9800681d3154400340e78a9e001a072c54d000d038e2a5800681c3144400140db8a1e000a06cc509000d035e283800681ab141400340d38a06001a05ec4ff000d02e627c80068153130c00140a78982000a052c007097e0012051c007097a0012050c0070976001204fc007096e001204ec007096a001204dc00309660002047c00309620002044c003095e0002043c003095a0002041c0030956000203fc0030952000203bc009094a002a03ac0090946002a039c0090942002a038c009093e002a037c009093a002a036c0090936002a035c497001101a6244800880cf10ec004406584aa0012031c24b00090186113800080bf0894000405d8442000202dc21b001101660b5800480a705a4002404f82ce0012026c1650009012e0a08000808b04fc0004043827a000201ec13b000100e60508004806f01dc000403580e60002019c06f000100be0348004805b0194002402b80c20012014c05f0009009e02e8004804b00bc0004023805a0002010c0290001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7e410e84a48a9b3bb41e28eee8a97258c30886e709f90d864a8836114e5050e0c6836f0292050a212ca7914aa10922a3c0cb0356080c0f4442987a610a21c4c38914e50bbe0c582ee837306bc0dc426784c6099c1084545943a25845044533860a2b5c18345318b0e1b8c100411b94e600bc015811a8a5f0c2455483028a3f244c58a891a8a3729dc38c8b050e2d045608a81188157063c05543c3878629f228cc71514ed145e3898a768a2b1c6453b4007800e1f42170c2e114f5000600087e0833b06744f04513800a209a249c1bd092514460c7855e8a1f231c53d450d918629ea115c0010455142e04c8a710a8d14264628a7a8a0f000c285450583322562281c18d02850b8e1718a7a85cb0b9453d42e985d229ea1b3c19906cd0b9e1738a7a8a03065432344ff831601e2018c1890061095e002825689fb0634302421f800e087a27dc1bd14b113e63c28a7889ef1c4453b4113822629ca088c11114e507960f28a7883c3078453c44ef83161462272c5d514e5138e2e58a72897b174c53944998b9a29ca193c78714f1092e2e78a72844f1df453c4009801212620eac743064d02d612580b5188e040461e8c3f189217845398c29185a305c0ea8bfd019a2ffa0dfcbfd0b0a2ffa05ac4bd044e30a461381bf044e309c25e80b503aa30646008225091e074411081f9094a08745c78a9d172106fe6098c17037e075205acbfd016a2ffa270c20303d1135e53c877f164a1e0a266ca770a5a287c30e87108997249c2b98218819309ac1378180818b0324062818089931e3c29685b0898f244459f8916898b331435d8cc689870dd40c04117822e29ca260c8e911e22a22252c4a51745089e1138c3086cb0d9478844bf86ca3c3a25ec227186507460e88bce891f123c5ef44bb94ee14ac216ca770e8a1c5220dc42d08362a1a25ccd1b0e92347225bc403078a0da41fa44b594ee1d0c3098718896738cc4708e34896324ac1f389131062060a257c4df10a512b636481a7030e12ae0028184895335641068d56894f34a468d8acb1a3911fe6f1887d1bc910962c0877c878b109453e4311853e11fc0c342bf94322854544423d87ea2b641f642298a860afa106c7bb14f208343e28a72844729e40f783ba83bf29e40f781df03f706dc0da818083db150c2e541cd878a29f20e4c189099907161e782f4838729dc38c8b1b0e29070653b8a1d01ef184438840f5914222740c140a786220c34543400b8386129c0e081c503a631cc0e482290446002c05381cd03da313c61e8c5117fa07ec07a8bff187e162c5e640f597a62fac07b8bff17fa30fc61e8bdb17ba03d42dc8a7281ef2fe45f28bf7181a307c07b8c348447088c603823d0202306a114c23d020208a460f8c3700163142253cc911935070e6588caf094e070c64f44a783a631bc12a8269049b324464c41d3849a129c1138c3703a608a461044a7989a089c6188c271852312c61f8abb1879089e0e98c1d183607ec0eac1c71805074e0e382231811071e11384a70952074c0ea84a5038d12a60e88bd0894f123c5f044a5973e13d45d044a39aca001c6b344a19b3e00146d0449f9b5a20dc6d7449d893a29cc73783611cd9127673689511cdd126e77184051dc9125e79781bd1e6108b679b80091e7108a61118c0d045a123c0e68be8844708a424b81d10445125e2478be4892b364c53e82491b21124653b8a1d0c361c42247cbdb01322f72246cc3d187e17d4245c5ef030d12266ee8df11be6378c6f28dd715ba373a243c8311256134c426448592561374417884c88ff1fc442a447b8e8a1d0c14f44778a4e1c6a237c71714ed11ae30d871687b33b0c1ec8ec4889b29dc50f8712821729dc093810b0e250366354811d01b2061a225ca7301d203e42e64443887e1d5417b44418e1e29da08ec6a5023a1aa221fc7590eba0a7a15cc7bf0c521a92102c2b904090856210821480c70bfc0318304887b10240ba412b821604ac353443b8bb6061a21cc3d107a6061221bc0b70176060221aca7b0fea249444f8a1b0865039653985cf01ca172a219c8c114f510c6230837108ad10be47788f5030d10ae48c8b17123510a60a682f4884f0f4c0a683ac883b0fd456d83ee875f0f4c0a683ae883329e410381e0882f24ec4a28a888827090418d8300859f22d4167440b905e060a1f3c8b3105e244a1f2c56d116a244a1b2cf0b1e1a0d945108a7a858b0b1415d8567073d0f7e6658ce087af251c48e43cb8a6e1ce208cc11914e50f261be842107d90f1e4648a7a878315b445a8918869b28bc1a643bd8a360bba1c6c92b07190eee0ef8a7887670f7c54343a79dee067477c439392560e4a1d0cac903bd0e7e4158918873b38cc18a8e348737061c3f888c8873328bc51b82f6822b29cc5538114813302642a28a72872f381c70d43959cf6066473e438b9e2e0e2a1c9c56710562464191cb4706450e4614f8852871b15cc52a882b122906960d28f2287170694790437b86f629ea0dcc1b914ee1d0c39e438992a213cc1a843878ac214621bdc2e515a60b9a1bccec307aa3b121b2cf0b08ce3c321b1c9db07d90d7e4388aff10dd0d5e4268b3d1095069678e81a51e3d0d461a88a7286a724ac19143518b962c342e6434d946e2a221a5c56d0b590cfe41582de866729e40d781dc864f1cf459787348647)) (q (ReplayFast.packedGroup 6 0x1cf2217ce33085e38d2074c0e901c61422076c10501da1422366c29314e51b1e311873d02761a9a361c3c701de10ca35fc62303a91af63f480008d7707f410583cc8d7306ac0d681808d6b07f417846b190d62cdc43644e989d221aa357ca7903de0bc2356ccc50d82331a351ca7d1d5e0de42ea8ebb1d9a19fa350cd810476360a1e7cd810fee360a1e6c3cf07991a1e2e6855d0b9e39542e882870d0d1a4e3a086928d37061c18887f10d332be4429469789e629ca34ac4fd03051a4e3a38a888d2338ac720468f94f2081c0ee433384060cca033c067150d1a3614f81870d171ff443846878baa3a5433f8ea51d763b3233fc5eb093a06942b0824d071609a233ec67d14f10f361e68a868cfb07bc20c41b9835e195c58581b88cf71d140c34679840629ca33bc6490c9a060a33accfb1a1d19b64278b3310a1199e3a287388cc714ac465465f8c2613da32ec7450a761ce232dca73129a29cc2a184f309c516ce26c884f0c7a035c58085b28cb3148427744cf899e072232bc623027b1d0c39d4129827a04a439d465189ca2c24125464f8fea191e42680d310a90e6e53d829b053214ac1cd464589b2176c2d9464388061072320ca7b0fea28a4219463f92661374296879d0b5906e631181b88c671e4c319411194e6032c101811088cf28ac2338a7a8c0f29ec29586068c7b035c06985ae8c7713dc076846e836706cc0d885f08c731cec39c86230a6e0a7a31bc24911aa0bfa31ac78d0c67192c3c4417b82ea2af40bd462f878a1084433462d8a6e17642eb462b89a60722313c6550ca6060a312c099012e138a310c7e70ff2000230ec35501660cc206cc86710d6054406c461781f2041400344d589aa07221b7c36f06da060230aca7b0a4a28a4303ca7b0fea156a302c47b053e180e30c85168c031fac00044c394f614ac28c81050a1108be1b984c2845708bc11545ff848a08aa118c1b3036206020cbc2310455064e0c98197030917f60658355066117ee23084568bf315e427745f184e609d40c045ed92c2258c0c1458b92c2157e40180008abb3904721839d1c4e38247094233846208cc2adca7b124a10ca15aca790caa1624113421588020da410a41bd925206f43cf82b4850b3a3c73182848ab338e472645579c1e38a22aace0f1c45154e6f48dfe844308846e945519b7e374a251cdbf1bb1127e251849e8a9f348469b45499a4234f229fccf71a1512a667b8d108937126c670423f847e32f2250cca31979125611f8cb684e3328c65b425184a2157c708425184a21574700425184a212a46f54251844212846ea4221892a088412882711b11125624a8dc0844314fc110855b1a9d14fe29f85591a7114fe25685571a4512b625685551a1912b6256855319f112b624d855119c5126e12c854f1999096611f8259197108fe127823f194901e60c580b700fa06b403c44978d82067c2564387916214840c586eb0a7e0e1a1dec18b0a6a0ef21d3c7cb0a91071e0e3858a83f3071c61681f909363112127c1c7049e125c6174365874e0d92252c4a506c9158e1d385628bd712942b145e99d823b4a2f3cebf1da5177e7608ed08bab3afc76845d39d2e3aaa2e8ce971d51173e72c82888b9b38c472345cb9c5e391a2e4ce311c8917167178e448b87381c70e45c19bbe37d22dfcde11be916f66f08df68b73097c6e541ff9a8607fa2dbcd4503fd167668c8d2c8b37345c69645999a3234ba2cacced1a0516466778d048017002c66c458f8016335a2c5cc2d049d071e2c581c71809162e6008c18845b3c9c11642699e4a08b212acf271e5509367928f2a816b02d4660421d816a32fa005c0b50016330a0e9c21d194d02d62c5824d04d2095405a81d318e1162e10e8cac8aeb0874654422d9e5208b20d2cf1903490d9678483648ac73c1c1b244bf9e0a12fa2b0cf03097d0e9e77083a6894b3b7c1d3449d9db61292247ced7091d0a267358288850f39a414343959cce0e5424e8e74872b0e54741455f9bfa15766f384a99ba2128624a8dbc84bf363c12f425b9b1a096a129cd8b04a5127e6c38250892b09c424f84a11b0a12546ca44a18942368a24fc49f1b6107fe6aa81fe8487354c12142259aa20892251cd4d044109c62ad82710946352c2548d5a8947128c6b4455b9a6a156668f85579a12155667a855399be1546664854f996a096611f8ca0849f310c0fc423f8936153c12c824f18ca310411f454f9922324a24dcc2b092f300460a41d197220742146cb8f03a108b6146822d092e3cd2116c22d1e790a36146849b092e3cca24dc22d1e750e9e1d38ef509363baa1d3c3a71dfd12962528ef309363ba2252c3a71df9123e2478ef109363b9a247c3a71df50a26144849d1cf10a261ca8e86850f0a1c24e8e76850f0e547424285850a12747394285872a3a0212fc25f050a12546ce4285894236aa12fc49f1b71096e12d825f092a366a12fc4a11b51096e24f8db684a7094c12d84951b31096e2508da684a7127c6da425184a2094c24a8d9684a712846d24251893e36ca0ffc1ff04a212a46b14251894635c2121c289048612a46b04243894635ba112c287044a12a46af4225894635b2110c285044212a46ae4221894635aa10ec21d04be02d46358252843b324464b41f983f2096c128824318cd07e66488c9483a3089424781d10442) (ReplayFast.packedGroup 6 0x14d6457858a86db1b8c29285f8832f0db41228196845709841bf822a8a3b22cc300450d8a1a29ea206c6db0a3a14d4277434386861032250c28d0941207610687b303c1045e291854105dd022e539808b022d044e5398119156a044a40dca1f1419206651e8a0c902f0dfc1c08180902b1b9450448138c4e1e22407c52d1015203626c885290171fd451488ca9013183427b46338ae61ec43788632900f0df453e4805906e249448c449194ee14b43ce84908aef2464215857705e1200614b87ff88020fba3fdce55050d1fe63d880d881a303440c047f7817e03ca355c6b70d551bfe24986fe8fb329dc3ec84f68d97033c27f45758186031c0c0449b8aea17420cec6cb0339096612c849b07be066c65947f39c7a1fb63c18e51072919fe35b867e8ddb1bbc3768182825b30fc61e812d0bc229ca3f3cde310fa37922accde315ba3792142c5590509102e418840a8fcb251c3f1c4f310d51a2e49f868a8fc329cc4a384e28fbf251c493891c8fbb29e41138b0f09f11cde39c8b1d0e6d119e2338a768fb729cc10181168f9f15b429086db0f9d1f6659384408faf341c25c8d0f1a491e9e4a38a7285bf15dc3d3421184222c4416f47d592362c44488474b943e1d2a3e9c74b14f512d653b879d09691f4653b874303f11f3e456854109dd0fee1ff83fa894f34ac2538d071a1d1abe1548479086117fe44f86ae89a30dfc2ff41c989e2193426881c88f9b0d844a3802887b3249c48943b39d863b141ec83b28f9707bc0ba47c9812613fa3e3c0ad015e06023e2c47d1d4914a629481868b1316242c381828f87092429747c19066000440188070a5d1ef61828ad506050ba653d82e915460b8a3ddc23703091ee604b83048f6b1e3c29685ac856b0ad453c47af80060c6c0c247ad943e13da3d5c9b9151118064b086008f5315cc3d3c92b1225180641786008f4720bc000473b841a1cea15ac7b1056905de0a7817682ab055428147a188fe37b2323c8550c8e058c0c3479f94e6047c04681168f3729e405f871e8f2f3314663819f034e06123c9c09705fd10ee2ec843a809b05cc02681748f0f20ac49589148f0b048c0928a8684570a9c122822a80cb01940c246a38f6e18d2343c9470b0224422f4c5ed0c01173e53d8a1f0e99153653c857314aa135a1e7c54d0bd10c9e2b28326840f153410383cf1be638146f686868b73153435144a58a9a12922bac2070b9d0a161e782070509123e2a6848e872b081c1ca428d851a15d224fc3cd093d094e1e6825284b70f3412d423f879a16e210ec28d0439074e14681d283a30744146823e816b0a3405a425183a20f3414682511c4508860e8828d079a0882256c28d03a212b224ac1d1051a125224dc28d03a2126a12cc28d03a20962127c28d03a2093a080c28d03a204022cac00b0b29164600585908bd715342f543658a9a0d922b1c54d0ac512762a6849c8ba70f3c2e945d1879e1742143c207050d0a261038e5b05111e0e1e78e9288fb0f3c74a43598ad615bc0c1423b8fee08ec53d421388fa107c1ac821300111e060af85028af715ec45a89108eff091417f477d82e600b40bc477594f6060c3b687e908651dce53b86d70ee31d140e1476f83de05ca124c24914f914362868b330a111db645288a703051d2e493874a8ed71bc451e8a068bc330fc2f08c3c879729ec705839d07951d8620483f187de2bac1f8473594f207bc0f346df927e2472357c92512250fce20483f28d431cd459387328b1f20a441681828aff1b7c53b400b851a163c0058cb30335002e10e800a879f3a241bb8e8a851b3184631814e83a3074426f828c879b0f3c3508a7a840f397c49b8e5c839b29e405882070d5d01ae53e83c3039a01ac1e643f988420fe226ac57f09da13523afc4c5193d1d6e53e824708420f0a071ca770e8a07e4071873886830d041a38a868cfb29e4058867c8eb321b408e829e8eaf0904187852e81b70ce419840a981b602a40c140c1818202fc48947538af615fc0c1405780ae00ec0184751839e14b4173474f947a120c18445af8bb613643228b010b5d199e29b866689cb29cc2ec853709c91d3653d87f70e9714b4219437b839e14b41bd473f8e522c04301472d90a6215426f840502e5180e53b87430c051ca653b87430c3211ba392c7990f460bda32fc84f02b6213209cc4f70272146209eca770f3a197a01fc03f0061042e53b810b0279034e06b80d30b551c8e539854306a1049e09386a68bcb10e417645e38bca178c544471f94f207bc178471d88060fba107c6b30c46083a34dc29f0d351a1e7018e191c561a1a38cc29f030e1fcc42a46998d32215224cc3c510d511d623a845680f3024403c40e781d6039c0fc43fb87f62a1a073c0e701e2126233fc6b3030d17a675e85e90cfe3b3476783791d5a3ada075c0eb01c6126238bceb71d911036206870e8e2b0f34166c46305991c4e53b87450a5607e2388ca770f2e1d0428d470f88ca124a1e5ce131c4e38f20fcca770a2e2c6428c41c7853e11ec1e54101838e04040fc470d9b86375a385c6130f3a085a384ca7b01020c4c1bd419b998a066c66347079c660c7c71a470389d6061a37fc3cd07611bf67508eb68def29dc53d80ed0a56113237ac24d04d11ba666286c9198d1b566798cfa8da7046403182928da3067454446cf81d2))) (q (q (ReplayFast.packedGroup 6 0x15042914965853e215a4adc49512b5157e3f7855e8a1f14b4287491f86ca12fc48f495f8e0e06144aece33063638d24adc3df0ebe03323d7ce331c6a1c1c3d7842e92b31fd421946c98f4a0792360c6c10d92061a220c66d09b20c4209dca1f14ed049e09584410276049a4abc7a500d103b60ae80ed030d1bae49987748dcf1b9c3758774858b251c162495582921dba4a9c14f02f125462b884d30b59253e3608174929b225c49f89188d6b29e40f586b492970e7470448818e8a1d0c3498881030d247e0d2838b0de915862b0838a88b3116422e8a869217159c47bc94312312166401835e8b73242c47b4259923e0a1c2dc40cd9216033412c43cf923e0f3a103c859123e081a2e1c91f0b71154e42c855288fb21642e1439790b20e5a0e8c0cd03a1094642c80cd121611f41284221819a242c11044ad819a242c2564495819a1252080c0cd02010f7e48583de8b2b242c2ca400b9216002c6768d04834b247c0d2438b923e0e2a4a4c8591c0525064858ce88d6f242c672464190b23812287c9330c81110e0e186b682b7034c14c818702b6143a157c443055e0bda49ec15d12190bee0ae82fa8cf71d0c33d493b8292140a35bc5190a36119c35b4069829e13da033c3ad00ce0ea403483ac9273169c42649358b0602fc0588a5514e6251c3c3492f8a7e15262a48224925b011c42f4929943a205242fc149082205ca1adca0d1696217a004c35b0011206e44f881a8ab315646e7491f94fa3c4c2418f148b23242c674859092233454253490f921a16d2382c6270f6e1e222dac5b115ee16d217dc705099216b405e82fa921b13dc17d85189217336c2bf8cdc906b1f1475d4833906620d40c149018a9e127a1a1c1f1068523fe53c82030aea0772418c571125620c448a41c98ae220d40e448fd8aaa0a1247dc307155a0c2247bc0cd0f2e04b412c48f394f2080c06581dc849f080c0f780b103d106fe12780cd97fa2ffc0df80cd14e5218e67e8d0f10c521ce4a3887291530e546ed47a391521e8a127c24f0202178461448eb86e2190a474ca7b124a0f1a26ac83109a91d8e3d28763103d0a8e11d82390e9504c609882a306cd0c7e046831e91cb00ec0b942ef81320bba45bca73040622da470c185046e0b223c9c4810f251eee3dd82bd11c20612471c313011a14ca26bca790f1e135a470c43904ad236e53c86e509ad23660a7851491ab025c18048d3844a349469d431f863e14ca468c4550775233e153818091931fb4750430185fe2b7c18048c787961fb2462c2bd0eae0c1404681849183249c460474b8e9629ea413c42d104d230e0a483a8918314b446548bd94f614b43ef48b982be050a112c47d0449127e23e849e848711f412145b788fa16da0ffc47d03fd088623e8220916f29cc1aa82a5012e14cc01482bc916311841b583b0915f091c1af47df94f6287c21942e78ace1f7a11aca7b030a0af411a82e6915b159c495891c914f06040a4836f86de10e417a449988421262452c51909ee16ac05c82fa91470c141818361049221c2404ca770a5a2022450c0cb0ad2196a44ec041034e1f2a22fc45f0925152e314854a80730c2401c82fe912b11cc2418a0e91272d1c48c4393928e0e4a448ca1f1136282a156c2a5055a0862447c0470edd22262b2878f0f1112ce2598e1e8dab34a425384b90da91cee17883a10e752216383842f000610e2441c6f114a228dc50644db853e0c4426d866c90df13b42b746ab89d61aaa434c40907dd1bb63d886ed030618a439e486589e61edc08e48639a4e33c429f465b8cb61efc5394861906a13c4433442b924a20ac21546b78752053a359c925073d1a8e27586b70d510a6e14d8a7a8d2b295437286a28a5302c4539405380a60ec214dc529053519263d284f68c1f020c04486490c1e18a434a439f927e0e7a280c6130e861acc28046798cf2077242fc823140d217604b835505fd17ce2f984d90b5511f66a487a51a8d02d623e80b510b632ea05ac0b519a5216e6628cc7158e32ca42ccdfb1bf20ab44518a7a8c5729dc50e84f68adf15bc31546958bda1a52425ca770dca287c296814f0f1e13da422c56d040115f63d887bf108a29e22bcc5790afa060a291c52309dd21160658a72908329dc50f86dd03f120f653983550051202653b8a1f0f3a1b9c40446738ce219cc27b483b993e12846678cd1033632cc13843d994f202fc0f783a194f20e8417840f581ea0f62199c33314f1209e09c8186904b38f471f84b31c3e1552411c2ad113e29ea391ca73129a1c8a2cec89f0b39208615e8302903f29e41dd8ab503c9167650d86048b3316742cc8d1b1a3a344c5658d06901f0b7c0ee4805924a227c48e460594122cbc50845d394aa0eea2e8ca73184e06fc080402d875a05e40b9802d08710f363028a7685130a241e6425385121742112c22504a5087610e8cd288fb02d466a43cd88fa174a143c47d1d4d097e1438e391ca5096e12d83cd04be37323c1c25b1b910e5612d8dc6850f0e543c140d19cae0a1a067c0cf01a115a6066856914e51616066858514e51e963d28a768b0703342c18a728e7f17c440245e9811e17a20dcc57f0371130e2618a768c9b24cc40741558dca15120a2c14502a90c9e53c87b7064d135632684d480af02bc02b46378e7e29da300c78f0f4a0bc22c5c4830c6d) (ReplayFast.packedGroup 6 0x193428780f70b9a0aa423987c3010d05961cf89131232387c0b5836102ca251c15484730b8a238c2998c290a5e1d5c3cb8097000a0edc68387d71d863abc25c853f07c624046e1838b0aa225242a98e2b125a39043f687fb050e0a2475d85df12960a1436e8a4904a2180c61f8c3d091a03e42fb88ed0f56191a3efc3710e391ee653987e509e6049c14f476385de060a14cca770a5a28a42e682990f9e060c36c860288f311e43dc45cd94ee28a446f893f100621c414f83cd0c321d8c3ec45938b0a173207bc52d145224943fa85710ada060c30886d901ee145c2c9847b10a51e9e2b3897c8c1716142ba85cd8f4e24620f4c1fb03de07a22b5c6d70cf6146a2afc4a90b9913f64308182815b29cc056856a84d31b5c33d871a8383182c27e4001924e14b451485850ace15c42b683bb14e617b43d286dd0382060c3f7855f00021f7c4658a7d04920aa418a84730a5d093612682688a9b29e4372878f0a99272630c843f08dd271e39e8b0b0cad0bae3eb83e2806700cc175496794ee1b843c78966864f1e3c19349af820209c24d6cddb134b37c44a0495f812213fa4a5cea31d6e3b3c24e8365049a252c13449539bb637c423e85c512a5256636b88888e4729cc27987bf0e45254e6eb8941134638ac4d6494b932e123c1bc8ec88b13161c2c486270a951c062a887ed0aa624b22b5c0930231128e7168e4087b716241ed41a3998a068c663438b894611fc4d142c99d920e2a091c58707b5048608f812302420b2214dc84b07510286050809d053515062b585408c83269466245b98b721542307ccc50d82331a17dca7b0e020bea044c07f011116de04d86f30c1d096e2db825a83ff07fc12d423f8b6e08fa12ac1ff047d06960d28254849b0694126447d8c8211f24a4c6411c3125063208e16843b08744a040b5816a2502121cd4104851ade66886b6923f120c53e415b82b629ea228c0b1123d11162288444858b24ac16248a383f2254a3dec7bd1145117622e8a7a86930d2453d489992b229ea2afc8990abd0cce2c28332849f06bc127486f8caa21ba34ac5810d2917a61bb83f4810f021c2f4450f8a1e29ea3b1c57f0ec50bb61768a7c828b0e040a24197854e065a496c94b07951166072829e87b7249436f4067824604943c2806708b20f6c1d5491f83de138207bc0f714ed0f761ee83db03090f861f08ec291eb34c41f148ef8f621b5c3c445499a4a152241dc56d0ae2060a3fbc3df09511a9651488c089db13b4352479f893a123c48f4143805a0eb43cf83b903b2050a16cc1ef06720af416c804102421fda383c83b0d6d1bd61db80390a5e000c41387f111de232a373c14f0a2d0b2609282c88ba307bc49642c986d6116416445cd89723492261ca7702ba1b9c09c84c28437092410d41cd8ba206fc0e68c128b23069437a454f893e0c244d78302871302641c444bf853e1f9224fc50f15c619321e7cc3f026630f21c5c365091e069425f8255071608b21d8c14302920ee41d643498fe223bc474431986920c64184422186922a1a07ace99193e074c05a8591128233fc2cc81ff1a2634a469f824304b61e0c6ed85bd1be2190423e8e171c56173424d8c13020232cc13880050a7e153c24f8dc51bae37b44a48e130aba389c3fd87c5079e3a843f6894b1c7a154c383895d0aa21e5c6dd8221082230fc61e84270266257a044c08901e90eae1d88abd0755141e2a9882488bb14ac47a850c867b103c22e833d03ee124a033c123024a019c149436d8a7a0db209bc4eb0a0d04d661e8135026d2706233846112790abe53b82af0e4a146206ac73b0f4a146205cc0d501721a9a2f9c67b0be61a4a2f0cc13193e29cc61385e10199269e1438eba92f307ac0f445b9893e263c4cc854e800b304c64f89a707be00142dc46db94ee1b6c2b68827029b25e42d64067829a019a33ec5d1037e19f460949bd94f210dc11147a18f4225224ddca79017e088a4d9cdd713450c767198e3506320c7454349b1854a029c29943d3854a029c1844039876e0ed41e98038935f02641c449ad9c82384c3fd8e2705121fcc12c49ab9a7e090a3bfc47303020a443bf49a9999e1ada4d3cc13193e0f7c06686ad0919269624b8cc6934737b44a449a1924a162410c42259a4a08924cfc27107bd2676492851e8f930124023884c81eb15b407a444192661102112cdd71a7608946e143e187c23b12062c0c50f91266e1ef8cfc93330f7c29f46f58dea123c4cbc4bf0715265629f89009327389c4c8cded1292384a4acca1b12b1236e3c788da931f33146638797031e1b02103ce1f1a261b5469f8243072a343c69285bf1bb634ec6f882250c82370c23e8dd7040d0f8e69d822480cb0f7c67e8d0e80730c2401c8064826f04dc54343e187c20f8c0c24441853e11024c6c4d9109d262e3d8820e89a30b04268494b9c2a389c412894b1c79254e28c85170f4a254a21fc43f055d1116222829100860ea2367c7450d9d26262a88552878f054c0a583c6930f1b6436d8182930b237c2864815943e20524c1cd1b0e92347202dc1dd00b60eea261c4c3030d260622483a88ddf18a427e406987620eb423380688a831bbc2a0497f8c361f62199c5730ace0ccc539495b9966256a4bec947123125e605e85b092ef1b7453b497594ee14b40e049678a5a03de51480f68a83)) (q (ReplayFast.packedGroup 6 0x48423088b107520edc36e814f0a5e1f64226830d05a20af43d287490e1e1bfc0d086bb02290486492806b084220ac3d38a7300020dc42018a770a5a11cc50f83c50a1a1b7418d83611552246c22f8a49149e117447882af0f790456097821e80d7019c53e805b800204542398371080629dc50f8a7904e609d419781fb00b60eec0ee84310f4a07c429686dd00d214341db83b9063201aa08ac3710e39019e000806714fa29dc50f81210dca0452090c421105629dc50f83c50536058a033ca77143e019c53b86e5022b059453b406794ee287c0338a7c815f0a7c0e0406780ce00041b8840314ee0f142108415083e046405782bb055210ac1b0894703620a4408a892502420ccc29687b50992057426c848a822b04541f740af878a108408c892505860d543c980af09d90b0e215836108f202bc3c941158046009408a41b1836222e208cca730f6e198a057c3b7116211741ed406794fa29dc50f882b083e10540008371080629dc36b87b1124a0f14033842b06c2251c53983eb05520b0c09080af05f6027c05287430c461cf404c811909ea0474095856b0eca1d9c48942fb94ee14b41f582a9124a10cc3f4806714ee05741608a5513410b0e53b86d70a5a1e3c2b987d905f6110a160c6d70f62194c31482c30d9e1c0a057c2c108060dc405787c7088a0ec21f5c0670856251c539836108e600041b88403124a0cf653b86d70a5a1e3c37a806880cf11cc0008371080629dc36b89250576173415d841f082a00041b8840314ee1b5c3d883c5067a1d8c32b87430c461cf404c80671056251c279862f07d60cac2c5406794e602cc0338355023213d4095852d0a2d1d8e00082bb084220ac239837114ee1b5c3d88925078a198c3b183c50f62108433182bb1056249453b832b0a5a11cc000840306e2108453b86d7078a0c6c458878f0de91d8e059835501b614b439445cd8b9a14b43c78a7300d20d5437a472988060c6e213815d0a1a0c7c18d8105085a145c3d2814f00590c6e14f8187000613ac0c2886d06361f0a331c82b14e616044a387e509e6116214dc40306e2118414d465d88060dc453c871d04e609d40fd837114ee287c21085fb0a5a0f14391881f0f4a1f640a783a908c2058c36e81388c3f1ec436b839a82c7129c14f81628bf720dc1f745cd94ee14b449986e50f1e159427b85af0992053c4e083a889db0aec276456f8a7a138a09ac135187d150609c82848a6313c42b74523810e189c3ac44ed86aa11e2268c65d0509129e295898482c71ac44928162890f1b5c414858f06b20db42a0852314e6026423ac3550a65031613980c50be1117e14f848687d7100c1f743d78b020f5a0d9ce3d01a1054e49680d0800300042118a7c8003000453e41238f6e13b2018c7831bb500060188001124a0f145758421105629dc514812302a60fac372850f08be0ce415d83550c3a11e40d982d708e9117e53985810f6e1f942798947123a21d443d80e501b2294c52681870ece27221f5c925000200c44158153024629dc2158361128e29cc1f582a908f20c5432643eb8a1e29da1edc42110560f1414f8487053e251c5398361105611e43c983490492061c0e0c4eb10d9054e53c81ef049e0e841ec859282471084000803102a60f1449f882b0fea249453b8a290532048c14241658a5a1e3c09c415394f207bc1d083d90b0a1aca091c82b0fea295429a81230c4e0f6c37c89630c3e0702018ca7d14ee00c436b87b1145224941e284211056117c1e287f514ee28a401887b10dae10841f5847302ca0aec41584a70c9a22ec18a86030f86054c53b86d714521e3c25d4153879a21b42758153030d129e2878a7688bf29cc2c084f3128e1f9407287f9123a0a7c3b3872883ef07dc22f4487884212641af84eb078e061a1f5c82b124a0ac649f82b10737188c3a189c68063059453b800114fa29e44dd81b7036a17c43cd820d017e28a43fa83c508420e6c15d847309a2077c01d803109ea0fac1aa80db0a1d0fae539894705e609242a7416594fa059452a84ca82cb10844158a77000224941e2816507d2121c2538a7903de20ac53b8a29124a1fd440f80b1036e06d438f8297041a0e6c15483ea894f29cc3df851f0fca251c23d89190b0a088c2bf89f50c71121e2878a7687d711cc2bf81ef14ee28a43fa849f0a5a14bc12281fb11ca053c28b87d908f6169c429439b9056249449f81b905630a1414cc8df0cc50a1614f868d09d61ac20b2caeb0e39058e275839a80032494000857314ee1ed426c878f0a5a28a40b286d7104e29f40a9c64d11ba058c0a9850f05621e3c24f8573078a1084239882b06be1ef4483809911de14c4043862682d7054c0c34165800220ac52a87a881ef10142048486800303dc4158a7d14ee14b43268a2914f224941e2842102ca09cc13a832b065e07ec00083bb03ba1e9410689510b5a16d426c80f90f7229dc28782b10a5a127c3268a2914f20a643ec85330c2211cc3e180870ec50596575871c81ef3b5449287df106e1e9c5398a7d15b611fc6e78c9f03a602d40058cb31976304c0df82710d6e34042cc8d33124a20dc6788cfb1a2a129c4d581ff0b8229dc24f8e330a5a19342878a291c9229e43fa83c501ee29dc28783eb14f2099413081fb055211cc2fd40f79b760e546ed8df108fa059453b849f0a5a) (q (ReplayFast.packedGroup 6 0x12e436e816315d617ec6598c9f182606fc13882a5073a1b7406d80010dba127c326852d09721fd450d8e1f084211fc6e780631a6636ec64f81d3016a002c6598cbb182606fc13886b71a02166412a85c11a0e344c36a89ab072a376c6f8847d0b8a24cc7808cf10c6e33ec3eb83e31b86375c4d189491c56390429f89010aa2154c49680d10512096412f832b0a66026442280fb0f4a12ec3ec81c312a225d4323896b030626fc4dc86050c42293c2f940fb865e33c424f86dd09721fd450d89331b76108423f80631a66373c1e28e1f1966341c64f82f10776083401a812f023a17c45398c29008603ec3968c3d10ea21f41288137131d058e67d80db1d321f5c29f83e31202370c2a8838b0aa625244968e2b1c82094c06887c50b8504de120825681b70a941ef80050bc233146638c2906aa238c0cf81a7092e1efc46284830ccd00b607482a500c629e420f841515d610841e281ef0f3626ec19c820d12ee00b407482a500c620ac4928a79017e25dc3cd820d0672286c3fa8137080a0fa442a80db0c3a0d8453b8a7309e61fd429688cb08960f3209bc06314f225dc3fa8a1b01d20a94575882b124a1e6c10689bb03de0fbc1958a770c6e14b4326849f0a66026401a85f100861cb443a887b08f60a7c41380f50e7100b6201871d02761c3c195811d14e607f447189b1005a00d402185f0823b29dc296882b0fca0b9c43a887b08f6292441386390f320e6207ac8f1146e1c92074c42108fe3b540318d331b9e2bac0008f011c3e327c0e98cb31976341c70480e9081205943b085fb1c92019c13886b7026e0e4c5398c29000a218c1f18a7719e212e428780f481d3387c704842108fe373c0318d331b76327c0e980b5001632cc65d80e9182606fc13886b71a02166412a85c1072e341c68986d513560e546ed8df1128238ac2e589331daa00047808a770972143c45e8e990fe233c467d87d707c6370c6eb89a31c2615747138253023a03443e285c2826f249413d840914f2223c3e5814f12ee29dc50f852d0dee10cc0ae851709ee20fc42486c10cf6168409b411d9c7a20944ae85b90aa503a620180631b763b546998aeb0002327c0e98cb319760fbc2fd811d15d6018c53c84210bf607bc00083c50f3608344bb8a77143e03a42878a7681d32494196832b0a5a058c5248a4f120e03a45178483055e1f944388a730b160c6c04c86be81d329dc085845f0e8a03a439c4163924a29dc50f852d0a122834173848314e61ca418f87430dce00b208ece4900ce09c435b813b14ee108423f8dcf1e02387c64f81d3016a002c680859904aa17046838d130daa26ac1ca8cf10239050e34b87e0823b12e470483971bb637c44a08e2b0b96341c67d87d707c6370c6eb8953134638cc4ae8e130aba0d244c78e270ff60f7c14482590a7e050a05ec0b10b25018e0d887b100c62bac08e84030002212c1d483ad076e0ed40b1813b034a1ec4575840310960ea41d683b7076a058c09d86f103821ddc3b480bd14ed07062a68a76834b069453b89330de21e3c2968155017a05743f4877b06b2181416081090e86085a0d8ca550995069637887b114aa1f720b1c2a505ae0c242978389060502f6499852d09921ed40ae80bd12190476031800115d604720a1c9010fda1544283412f8a1e0a9424f83b7076a14bc2a7411d82ca29dc3c786f10a5a070c3a0862b143612ec4b3888312661fd4326850f093e0f34152848710aa25ac4df89b914160d3447385f280c7018c53b40ad8bda1812031c0010de22bac50f811d0806018c152871d106e058c4928a5510360cac53984830679018e0d2811d15d6100c2138001143e1bc43d88421078a04bc38e8837124a295440d832d06560f5c241814314e617c404985330b16018c22e8759052602b2097c1a50002287c44186f10f6210841e2812f124a2954415881b084a181415a84f9044e28bc3c589090b0e0bdc435887109d60f1c0a3867b04361bb440880e9074e142a056c4f50159069608e8aeb0806109c1f785fb034a0a942a68779124a0cac1eb814314e617c416c81a0834b2bac20185fb0ca6195450f854d0ef2249419583d7028617c40c5852d0ee906860498532828724d40f781490285055649988bc823b000437887b1023a068452a81550b121e3c3c441a18de219540d08a7306da189c52a854483430a943788355124a29542ce81550bda16242928201101602640b5c3150a65058e492806a823b00043fa8a1f08421ec41e28163023a287c3bc86550c0a18542f6411d91d2295441586150c0e16740aa85ed0b1213c4267811d02d6148a0b1c6f114aa18540b1859c82cb098c4344163856a17b2097ca4b0f2213e2090c1a504590456000842314f901ae52a83d680cf0404614805b924e1e9a000c00100b6019c1b8840314ee14b41628a730276115422386dd103e255c1d4405b80ce000402d8a7d127e20ac2018a77143e249432e8919123601ac29687cf0ae204540c187e9100627f43d1406b86e229dc50f8421078a058c14284610a561d141d4814f0dba145a02dca7d0002019c02d8371080601ac53b8743143e029404f8925024220ac3d3412194e614b436e88270a2e1e940a78981103d045653b87430db2182428b406b94fa20ac239800106e2100c53b8a1f083e109c035806714f2249429687a714e6) (ReplayFast.packedGroup 6 0x94202bc26f00ad088611083d285ab006400a87968387007c00d8796812b025416a84fe822322d432c40c5906e0b6452a80c5128e1edc06e86f90ca6222453b40dd94aa21bc20740c585b2295413a827308561ae4136832b065a0cbc41b8a73012e080c08887db07d613d41fb842d01ba0bcc12482e5018a10ac539827504e61ae422840c5925615cc48e8805115622d453d88fb03860af41678195031a0a7c06285ef039e29dc3c785b485cb0924401879314f903761fb842b065629cc04b832f04060fac3ed82d906520cb449f89451206242406e854703de151c3d28a5505c9037648488f9128a0fdc43d887910ea21dc215832f065629cc04b87db05b209d413986b9065a03140e784e10f4a03742d885f714ee1b9415f890e85cb21ec43c887510ee025c53b86e50886073c293852d053e29ec0ca82bd060a11e4172891f08ce2832221ca770b6a243c2fb82be87ef29cc215832b012e044427a826d065a20dc21686b110da09241fb442d896e29f21fbc79314f90b6613a827308560cbc2168a7d04da13cc4a384430ace29f4240832f04ea09cc215832b065a09244a384f30d720e9c0ee820d07ee0b62221c2f3096d10b61d38a7285ab0b54182442b8a9a29da212c5bb0b69103e16788ac87ef189446b82fe87d729cc04b883c87bb053449e43db88020fda1d5c23707550f5e539843b030e14e425e43cd94ee287431b43ad875a29da1e3c6b909c10ec657b8850875b149c21643a784061ae40ee425794aa22ac12b8b4b0ed50e8e50e8a0a8637295418d439988120fc21c5c8370f4d0e261b0835512290e1653b8a7b143e18fc29688090ae215b43ba4383905612fa1b6c383070a114c4de435981920f221abc415083e1e121a6c92b0b5d0d261b0893f06090cf63d68a768637227c2654279819209e218cca7b113e1d2a189c40311850c363698a72861320ac40242fb8806255213dc82b09b507d613d888b03e90b9e3d281ef0b590a9e67d8d150da9091653b879d12fd02ae15382450a5d0236189808d023e02aa16cc4f30fc10b5e122879285a313744e18680858b1b8c27742c390f62032160c36908460fd207fcdbb01fd0ad62bf86e504450abe207870e853729e410186b903b90a46449878684f71a4c44681f480a7014c1d44193872e17120c8c193032109e602b818084a31e5412842698a5609a212cc93309ba0d5a056ca1b0159095e378881884a324c45258a1709f508b653e8eaf06f21c5a092c12506cd089e76a849c843f29f4239875a801311c4004421b99e233ec2af8a76811729cc08f808a842f34941214201926624e2099cc3f187a04cc10042078e8a11da100c12d07ba04d20e1c6270a6107061ca89ac8363027c30c8268834f150c39c40018002108c53e41a5829e1dba0cfcdf108f905de48084b914ed05ae0bd81770c91058e1b88642827725b4426413786e22002097c7a503de14b44a8411d81621c7a000c89f000103fe6e7847f1311019e11181b5036e019a074c87f11010346106857d03b9019e14b8868805b33ec3eb400194fa276c074802d000210840688a3d14f224fc4508977027620ac53b8067041a0bc43d2852d085a1502074c0e914f903ee49f806681d300b4074800101a103a601689db084224fc51e8927105625342c28977027629dc2968067163a03543a287430509036e31180d481a329543788a3d02762832033c39b09a1018e2b885ec806710cc46582a502d500b60168a7c805f09cc1b983ee805b3b540318d330842373c57580011e02387c64f81d3196632ec68380b5001611fc074839d005a10240b287610bf63924033892504e21adc6808d130b321b544d5825b0b8200cc13d8279081229e40f7888f017a1f2c02682230e3e010c14b82ab00fa00d40798393005e29cc15e80fe80670e4c614800514ee33c4431853f09720f8c48087831b8a375c24489a308fa25242e28e2b1c821fec14480d114e629dc24f86dd0fea14b450f892504f609e401987a509761f640e1895112ea0f344bd897310ae282c26c872b0cf6211408e4033881205cc40f885f07460a5c155803281a33a643e285c2805b03a4210847f1b9e018c6998dbb193e074c05a800b196632ec016882b00ce09c435b8d010b3209542e08d071a261b544d583951bb637c423e8e491daa03ec0318d331b76327c0e980b5001632cc65d84211056019c13886b71a02166412a8e4908fe373c0008f011a0e04bc0008063084220ac4928977073a373c6998c9f03a632cc65d806704e21adc7248f010fea387c23f8dbb193e074c05a800b1a02166412a85c11a0e344c36a89ab072a376c6f8847d0b8a29dc67884b90a5a127c67d87d707c6370c6eb89a3129238ac72087fb051209643f6892d0aa61544480853f07be034443a887d131e090406d412f9d320de453b8cf1097233ec1038eae81f70e4c614800510c60f8c6e18dd7073a387c210847f1be2268c4a48e2b1c8217143fd82891b76018c6998dcf000203ea08ec621030503fe07f853281f73c046838a7719e212e429f89010e02096206dc3d104ad034642a885312f6169c315402d8806387c074839d084211fc6e780631a6636ec64f81d3016a002c6598cbb005a304c0df82710d6e34042cc82550b82341c68986d513560e546ed8df108fa171476a8aeb00023c041f78a7719e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e74235427d8d72257a138ca7b04e204520d3ca3d034d09c611d8432838f1efc0e34231916a1bec2fc85c7122d086e19187a683c30c1c2978099123e1cca0e3c4f3128e18b20d4ccb3098a13d20d1c2a7135505d667882a6829707f44bc410f882a107c543410786d2109a06cc263071502ce4a3857a805724ac1f24027847609f200fc027005605d2008c95b0a7d003e2de85bf0ab2376a002ca77000a309c08087070436114c64f801f196609c41ef800f09f61ab432181a2801f041c1f18a730aca1edc0a583e30afe29cc18281b70aca331c08387b70166003c29e810f128e036441b842d002103663db836301b20ae42c7414b8296138a0d1c11907c5052e4a38a72821f0d6453e410789e629ca059ca730afe1d1427285370d061a2418281af0e79007e229801f084629f202fc92b0ae629541f383e51025007e20183f4800b001453e4013837e09c2008c4f30f7e18b406c400594ee00140df8c13020230a42168c9f03a60044059801f0f4a1e3c20c881d196632ec4a38012803f00140808c290f7e00140df8c1300220404614842d193e074c2bf801f080610aa00fccb309e632ec4a380130aca18b41aa805f09e6150c2eb859f003e1ff41ee82f2803f176c2bf843b0cf6007a02fc473057620ac1ee82f310d6092414f850705fe0264363401f82561452009c3e3135202cc53c81ef03c2041c08783d90afe0f7441586ad09e61f8c433829f10ea11ec0e385370bb2149c288898f052a23342094011800a04046148947003e10b42298c9f03a61efc279862d00260f8c33e8cb3197626a4307805f000a040461487bf003e251c279862d00260f8c64f81d30cfa32cc65d89a90c1e10b4229801082831e3c2968a290361004e00281011852007c2168453193e074c0098141081214c421581a30a4905063c7810118521efc00f894709e618b42bf882b12561e9c02f864308e20bcc1c1867b0282100c21588650256052c31341a3996613d20a5c5210a29017e41584f3014a21d41c18873083a052c20283b080271efc4a384f30c5a1ab4307801110560e0c009860f0d5a13cc415829f055221cc3fe84968027107453d8405088100461fc8531106e1f940a88866800b10b42298c9f0e0e086c1f1800f0a4632cc13883df0d5a1ba453b8005001a004441b84f90be2004c1548497127e1a34241818f00321e5a009c31b14f5004620183ee800b1c1c118801107c6086c64f8523196609c41ef8013185200146628cc70352068c00784530a8217c4030805f00ba153c0d7850b083e0fa40008a7b03ee0e3429c454f8a9a29da2a0c40307dd125e0e182d5092e11cc15e898f118a14bc43a836108bd14e623980a70a5d14c620483ee890720ac3c7893f09061a32009c70707c6086c64f8523196609c41ef842d0a62004c1e44531928e13cc2c087b10d5a18b41c1452584c20994118401384d609bc118400f801e004c118452388a6108c285c40307e912be3a1847b095d141e15d885c8a03073c45144ff8ae6135a27dc69d0d0a32cc663899e89f3003c00680c889ef0a7c257c98d0e31039607284ae89270b0c43d84d901c90f8e53c8d3309260f8a118c1fb11ea08c401644f5997626a224fca730af215bc0c1421b94ee33c410d83e3093e06bc69842e994f6029c174401f8202159c614401d818a187200cc01d003e006423083aa89df0f14211864b0d5113b608084e9872630a2035c82b00d51386493894c89a31efc2a186a0899f344c69444cb8c461402263c95b132910de6e7847f136507b653987bf03d910962c288970d650d6e53d874d0c7e04520bcc82305520d6a027c04f00b205e21cfc92b073d0f7613683c8871b24fc1c643759c660c8471a43738ca229ca162c2c50dca29da197ca7714f6227c50f83dc858b160c197837306ea033c21b857514e6295449583e714ee1e3c382878f14aa22d429082c5084a131a197ca770b061c7441b832f14e6032c495878f14aa0f9c1f2862711dd0cbe1c9832f0e3913262308072862f20ac18b43f986fa0fe20a1ca730f6e16040a1424b8306163c19340e5966a213a06bc0e50496035c0c3444b8cee1bba20dc36914f90a7641b82630d0d01ce239829c807f099401f407194e613cc225400980e601c420d8008892706bc016ca7719e200b20f9c1f309250c3e53b8a1f0a5a1462181c241061e0c0a25fc947105622b2178c20d0f620bc21e8c405078a0fd211bc23707a201a225ec5ed12510fe620483f88977101420e43f984ba0fe2253c5b70305127e68384b9125d125e23982a90ead122e1548a08810b29cc049883c80f701ec04284fe8913213c243cb3510a50b0620182c0890729dc293877288f30604117893a88e321ec274445f849222ba22eca7d06d21792228c58f0d7911363f6839d1c790eae1b583aa8617091c1ae830a8757061421c83aa84fb137c13e8852888b00041fa44438fe2215a215c42306fa0fd21eeca7b0ae6249c3c7852d07ba1322184c9470611103e201842887630ec442a43f78eda20521ddc7a50f1e0eea10ec21d198a02d40e98c9f158a331a1f5c6990e590e9e1d38a78825f249409740af813e02ba0d8c0a503610f4e2b58a76864f19542984305864e29e20fbc34703ed0b962538a7a82ab055453d40bd817e02f216cc7b312b1028605180a0811b02040464251938a) (ReplayFast.packedGroup 6 0xb1e2f38558851f0b1c1658313051d158634885608ac7373c23f85c08ac317543fd82d1106a048476685528abf126c3fd855d8baa20d42acc2d11d9a09342a9c49d04d1097e71e825e850f0a1c2ef45518f8a177a2a7ce2b0b95115e7158e4283ff07fc2cd400b8016166a215c1ff0b310b4678085ea85673c042b142699e021582037c06f0e29027604e826883c32bdc21541cd8f3a0b42088c56d022105f622b8a7a82db05f40b6409b8f6e0732006c0c3001900260378008811f023c04d40cd819a06fc0f04079856601e22a5c7130d350d96766849d1d420d94116859083a307444d44543872e172213fc41104fd10de6dd843684d3028c1344541925613da17bcd0709720bda1d5c12d079e0eaa256c82b1256245425687cd0579119620283f487ff1b943c7805e868f29ec44f850e80ab015401f41f394fa0b020c8c3ff08ca0d1c0f9405180a2064211bc2370309017e3d8805e8a7f07ec0a141c19b76373c23f81c084f7249413d453d8e9211ba21bcdc3086d14e623d885083ef101c0fb44e389c603fa29ace1f0aba09f4715443b9c3e172c2e28e2b073a382411a427d848610ec13e45239b9e00c4291448b9046122a298cdc51bae1e82292c2a506aa2312110c3b704410f2e1e588c88a4711fc4d243df88460da41ef444b88961fb228aca7b1c160e7447e450b920203fa283c617098114163fb8358833732ec0cd44778cf611da271c4e3120111de23b818689f7268c13e44f98ae6295402644ed9c660c9471a42359b8608d2146c99b0fed08d611a828c89cb03e432344e399e22662267c36106aa1f5219ac263066a17f2264c3710e390b4630d82d0895f270c18b448f932e3b5424744ad86921e1a235c82908d50136455804c87bb32cc082849507b909fe11c827e88bb29f4211845c8957047c67982a68463370c1184431855210c2254c40307e11286325898a809b24ac02644978d920eb2241c2ab119d11f61b8839488e3078c4cc812d0c8111ae3f5853488af24cc44c445188061df2225ce1f125911060df81a9193d10f6123848106ba2352082ccb302090a364d2828d087715646eb442b94ee29ec2968a1f09b2134c2614427841a1edc0ee44199256242a1edc1af0d5d09761b4842104ba0f6a1eec99b0ebe07821ccc6530a950e562f8871c837f06fc4d486b710b6004a1acc35914ed0e363fb83598972234a0cdc9a90335048e32a812281d303a433d433b8fea249442a4331927e0f72193ca770a5a28a4122431789ba24ac42741918846064217bcd0f042d0b663758a7a820304044d486b710b626ba082c43319761adc0d48c9f135d01ae2ca806a81e31d5407881050eba2a2420b8504853b1d1425741d188660742146cdf3128109f66f9894884e737cc23e42439be2252211ac7831bb9003e1ca800e84630e546ee421d843a33fa117c21d1a01002e10e800a816b02d467f4209816a34020ffc0b50015033606684a883c7033429f41e1819a33f20dfc1bf094105fe0df828c82030404250417191f607820b6c17102da05fc17b882b0d3107363708358801b003413e406d930e0e32004c06d0011026e04d8450819f033c30541c794aa18ca0d1c567038d0076152801c82870aa4264411d823a29e2057c09d015d046e4168326809b20ac36f402d8a9a01346138101023629cc14680b5083233c467f811f04b626ac1218d33005a1a54383406b8b3201aa08dc04d14e6046c279894702860134539811b128e13cc05d80b7034609cc1e28a7d102e08f20a1c0df14aa16040a18099039a102452a83c514fa0e641328261053a0fd440b86b903c507361398317057229f20d1c0bf0b0a20ac05e8b47062d046e12e876114f9037e0f783a0809b33c42ca804d14aa34cc0e68cff0b3207fc4d5811f04060472026c04d19e218cc2ca8d33039a33fc2cc81ff1356047c101811c811708bc400406b834607fa026cc9f03a602d40268d33011601ac026870704061e6c276408b883207fc4d5811f19e233fa035c04d1a66327c0e980b5085634040ff89ab19e20a9a026cc9f03a602d4045804d01be04040358c2881bf1c1c2158d0103fe26ac67882a68117327c0e980b51a0e10640458707084e096c0168242811720ac52a810105b230a4329894701b90136035843b105615cc02685ff088101360f78409008e013421e82030162025c08d809714f60d1410180b112560ab41c4808b0fb6037c11a406b8f6e1b943c78565041202c419d826300d5082602f8a55041224ac41786270a4208c2035c355066224ac411806a88830ae453e443b94aa34ca219c10105190b6608082d91851047e68384b9099d020608f808101e510ae0058d010b31109e6808d130da91066683800b0b36166425c8cf319fd0b9e49984d305cd104e53b852d06790fee33984da82ef12b40bb43f9825a0f3c255848c87d30a7c24384f687cf0fec1fa43e58bea17bc34d401d86720072184c23b02290aee2c08a55061101ce15d807287bf100c1fa43dd90560a121ecc91f08e6282a1d8c5850ae607721c6c1830c1a112a1c5c37d08ad0d66329888884531efc314822883db29cc4a181ec839b02d410e828d19660732139c839108621aa10fc631100e087a0cbc273032d0c8e35c88b903010c1e53e88170eb50c163518b1d0d550ae6131876080c715b4031429594ee)) (q (ReplayFast.packedGroup 6 0x29c048839508f200f41dc82f480e7295404d4053804a014c53b878f0dca20ac02f405383ba00942b9805314aa29dc3c786e5143a0d1c0fc8257073223bc53e80730caa189c1aa82a5059e04441de85211252283404c872b0362162c299871b030e0a7c18a896f12d2144a04dc09b01b907760128a7314aa29dc04d80dc809b385470f82350d22054c2aa8557051201320ccc42106d20fb2012c02514ed013612f804c82ab270c3f58484824f2d2c50640ad913e01fc056410f86d2190a068c7fb051201364d382c6804b00940aa893f10560344455892b14f229f445c810f073e013452788f3085a0b0453987e508060da41a684f310ea21dc43c802f07e20e541eb80cf065a0eec213837306a2177404c82bf0d96073c0934155833229f2068c02511561b7451e815507f607741cf80d083bb00940aa8a3d0dba0fec1d8842d041a0772068c0d1085a07761cd833083330da43214155880629f41b4841c80c3304c2208198804b07ac539815514fa0da453c8203105624ac08788f30e3a077445c8291004a030c2ba836100c20b5c1914177985229cc16a8176825f304c09741eb82aa0e4c53e80c5818a0da438e41a1925629ec2e782c282ab34cc6dd8d07182605fc25c81ff04aa068423f8dcf0b8220ac2018a7900a61b7470f8a7d1d5e0de41b481e114e630a476a881f07ea0b043d281f103d6107c20a844119e20c7410482a719f626ac17588a91b8610dc18985350b8a0b8c16f8e4902aa0a1a171ce09068e3a641b342df86d2100c53c80d101960d540cb82a5055e0fd41f8814b083e105413a89b1014e024c23c8631077e05c2161c3850001078620186dd0f7e0e4c27981a3128e10b4179838304921afc32b8099123e0fc4196832b05fd068653e83690c8506666788cfa82d304ec26985ec825f04bc1a5850482ab33c470f88c70896104c07f84871201053636e8493143a1e941d683cd07d21c64269896b0bda1484315410f94f215a42b3867881230aac0d0407392561364087809080a7014c52a807280a701cc53b89eb13fe014c4958a7906660dc420183f507b60d6a085cb010a2d014e53b805300e627d450089ff13d61d0c0858a73103e1e941878a7b028629f2085c10b14f9014e029883706e21c72087c07b0815014e0aa8073140227ac40f87a5075a014c475842d0661014e03989eb02aa280440f87a5075a100c1b889ff14ee23ac087829f12560fd41e28169030e000c16184eb047621ac482835b029a118415482e300a60af20b4ca7d028629ec296815c821f29e44958a0113d6207c3d281f103d60eb42cf82a913ea280427b8169137229f41be838b08ca107c20a810f014e06641a78533149e02642ac415594ee01cc4f58a0113ea29cc4ff8a7d02170b7c53c814314f6055429689330fe2078432282e7030e0794106810a83c329ec499852d0ad22c341dd81e10b550b7e333820d092d073633f81cc855f0cdc0f882ae825f14142628983193e158205ccc290aa501ce53b8073105602e43c786e500bd02e653e807308e629dc218839314e629e440f87a5105600ac4958a7b0a5a227c50f812f0eea203c0f084c305be10b410685ab0c5202e2077cc131c26385470580ff04b2240464f81e280e729f453b80ef06fa1b740a1807314f6119c2968933113e04f4138840307e90fee29d87450e6d03be53b814314f6227c499807308ce14b4286837d0dba100c2fd83f504e203bc1fd438b88b611a41c542e78f4a29ec2968933113e287c17384c28593128c3fd8e1f073a0b222cfca7b0a5a0142243c933182600442a98c3f187a184c1f2434b987e30f409685ef0c81024626c85b30c7a121a03dc521069500a6539809100f600a4470444d8aae1132251c39d094516761ce85c882fb32cc009405194f6227c0be4015802a0142121cdc50a62090a1e5c43707950b2671382c885bf1a3c41582de896302d421540838aa6240203fc08300fe15c425842e38476073c45f82e286cf387c709853506cd08a637982288b3715441b2c83506c9154e6598c13193e004c05142438486154a051c9990ebe028a019c355006516661e780108b2b131c07f45539c3e14d42a7855e88e324cc2498403106e0fc21b3ce2706cd110e74c855287130a7c221818682ef0f3c0bb40638432018c2ce42598fea270c12c40a39826028c4cc40dd928e20ac06e42ad855a0e242994335854a0cd2192cb3507d5028e35681e308e2028c24643219c6638d41908325021d129e0e484a68b270fc41fe89b0827725c409d459186f229f22c7c1a3070515ae49584ad855a12b22a9c5c904a606cc2ae428b873a0a2a220c17f08810a1e3fd8289050e269c1688ecd0aa60932165ce0b14f6158c1654545839201b20c2c56b030907e6459854481df1d1407781f88b1328f444842cb8a460e5c1654587843a047a2c1c5970825040627481008b0313a44d742cb9c3e0e74165457d89d210ca2bdc393185115767578a7d1d320de42ae457980620c4a2b2cdcf1b7622a421b85648adf09a4126456d8f4a11ba2b5c2410f7515966e1843b0a6a157a165c5c505950d9e0d982530ab90a061408366893b179c4a542c9906a3b3424e85c90fe6126c75082871d6e0b222b0c0cd11a515663498736848711fc121431388fe067a165c49b0ac10a2e2e484a30abd0a0e14582830249) (q (ReplayFast.packedGroup 6 0x11fc6e78dbb096209542e088a9033e0e742e480ad1c921fec144808918523b547578e1f0972341c22083e3086e231c70989a7093a0b2404d8e9901fe01ec04140ad804a29e401981b7036a11f2044c0250066114c0648a7914ee06bc0da81b70afe0e4c2f887bf097e068c4fd865706c60e0a026c92b067d00ce53e8a79004a02240d681ab15920134019889b14ee287c2968933019215fc415893f015a1cfc2f8833f0aee293c52487a5031e04e428c833d087e053c216840306d21a2c3588331114a0a6417280f109be137442382f502d60f540ce40ad88060fc2044c04d004a00cc0648a770afe28f41fd8a1f0a5a022453c857f147a0fec50f87230a5a032c21683310e86036a044c425085a0cc43a1862301a900ce064847f1b9e34cc6dd8c1302fe29e4012803319e212c412a85c1016a06b40d58ed514ee013450f852d126615fc53e8eaf011229f453c8025006606b40d58ac914ee01342bf80c50fea120450f852d126629e444f882b068e230418a80ab019e18041d085190e5e02b2062ca7d14e60e4c2f8840307e1022674c82c106d20de4659844110560e541538cfb1c920e4c4d58c291152067c2b2812f0026125464f8c3f187a04f41f24033819211fc6e78d331b7629dc25c8c1302fe341c0ff82550b8229e476a8e1f009a009453e8eaf19e202d408f89ab1152067c06280dd019211fc6e78d331b7629dc25c8c1302fe341c0ff82550b8233c405a811f135622a40cf8eaf14fa3b5470f804d143e14b449980250afe1fd412c84710c06327c21781bf0b8a33ec1758dc3086e14d4044804d14fa03140648a770a5a287c012857f0fea24cc44f882b068e230401982a5062a00d417780ef0fea287c44f88c1105614b43018933080a03dc19d829d09ee02e407a830e81df0fc413a85f1102e06341fa83c502d20f6450487c10f86241c27e40899c920e4c44f882b118202240688c29149e29243f98e2701de30fc61e848d09ca059c2fb88ed0f55037674c82c108060da41bc871d08820fd467d8415083e0bac6e184370876159429a8e4904a6032c1aa802f04ea227c0f0832d0342157435a8c2911c60abc0a989b101fe00d44808599114d03160648a770189028e20183a502e501ee4958a77004a15fc26e879d00f60372026c04d0192028c53e80250afe29dc495833f149e2924455839f02aa29e40c7836906f23a64705847f1b9e34cc6dd8c1302fe33c425882550b820e5c05a85691daa3abc1c98c2914e6392453d86b50582100c1d08cb3088201841fa81f1054e105420f89ab03820a2c7098437025e12040538495037604d409982cc831f15a4415892b08d6287441d83a10c221e94315846f0b1a10fc2444155809a028c06488ab073e15c42b4882b125624fc1e08ed514fa39247058a7b1a6611fc6e78a77004a15fc6dd8c1302fe341c25c8a3d03fe0fec12a85c1072e02e40c78c9f058206fc030820909560bdc0e0859d02a9063e1b4818f0736132c1ea816f88060bc40b782f4831f24fc4158285053e0f4418b415585d628f421b8e1309461fec144855d017328742f682a0814729ec1ce8e1f1d5e03240268393185239247058d3308fe373c53b8dbb182605fc67880b5096209542e083970b8a028c64f81bf054e33ec4d581c102963b5405c8cb3002604bc21b88c701a3164406840b9858229f2051c39d1c3e032423f8dcf1b76304c0bf8cf1096209542e083970b8a02d47578a7d1256392453b80250afe13743ce807b1daa037474c83790abe052c0e089ab054e1104160404d94fa013453c8025035606b42f8840307e101360648e0b1a66304c0bf80250afe29dc53c8a7b009a028c0aa818f0882082425589ab038210b451e83fb0806032c35a8ed5055e11fc6e78dbb1a0e12e40ff82550b820e5c53e836907e20fd420f8415064233c467d82eb086e384c25184430aae0cc41968329014e03fc1cd837b12021efc25a80b8831f0f7c53e4171831e149c11b4155804a05c40648a77009a00942bf8a3d07f628740aa41718afe0f320aac2a1066205341bb83d0829b20ac2a040ad943a24ac415814d0541028e391804d94f629e4012815501961ad402681ab035a0e842f881f114fa025c1aa82130b25013653d80c9073a387c7058d33182602b464f81bf02fe082425589ab14ee12e46838ed508fe373c6dd842b04aa17041cb85c514fa3abc0b882eb086e16441ef81e1009a32cc61480ff0026240467880a282e3304c0b8415594f200940aa81ab035a17c42548a7c82ab032453b80c594e6078453e40ad815a031206eca1d01b903160628a7c81bb270c26e892b1056055432f80dc82e306fc6788cfa815b36ec0648dcf1a66304c0bf81710882082425589ab1152382c53d839d1daa02b474c8e1f08fe341c53b84b903fe09542e083970b8a29f41bc806105d6370c21b83671d5d05c61ef8a7c815b29dc3ce84dd125601ec05640c9821e29f2022c26f008a03220a5ce1f073a1a42093c20d03fa029c0b84045808a0c1a06ec61b0f3a19dc31d81cc815b05542534089811202b204dce1f0a29014e0938a06807b16440684025804a29dc3c786e5007a20ac02f403d804a014c53b86e5065e29542b986e509ae1e3c47786550ca60b3c495882b123a0d840398a7309f229f415782c50296100c017836907e20fd413a841f082a) (ReplayFast.packedGroup 6 0x3b5403188d3072630a409780cd002604b41e78cb302c2117200bc4c5010a0054010800d14f629f41158ed5002e00a461480250d7222e447f401786d2103c10184810042100419a822b0726005c00d4025982605fc0108a7b010a003467880b51a660cd4724809b018e00fc02a80fd196611040308c3d092a0a9c03589ab004900a60868103007e0e9a00dc6b90646030c15580950051005e13284a8802b304c0bf802114fa29ec042800d19e212c405a83791d3234cc19a8e4901363abc08f89ab002a1e74010808514f60cd404d81c9098a304c0bf8a7d001a33c405a811f096234cc4d586dd06d2100411c83791d3239241158eaf081e3b5403182eb19f6110421183f3106e099400b8c13079e15ec0e84017857a005c0c582ab0122133c45982cf0a8a04244f6846f0fb21d0c3a883f9126e074410d8c28802f304c0c088a7031a04b416781d10faa251c6144015993e06fc67d82eb1daa018a006c053193e00842048a1d1a66021453d833514fa08ac36e84b91daa33c431b80c5002e003400a8361106234cc0298c9f1daa33c450e86dd0c6e031453e8a7b010a00841158409066a12e400b800d002a0d8435c82030dba07e450e882b0f0e00ac2b4883b0172079c308872f0ad9003635c8203012e12040ac814503960604241874900b21404006401594fa29ec0108085066a12e400b8481012e0c041208203002a02b4462882300fd005653d839d1c3e382c609817f037e0824035809b054e26ac2b183970b8a33ec7248dcf010a3abc53e82d50036058400a401b9966004c2828523029600f44638531072605da00bca7b073a387c7058c1302fe06fc104806b01360a9c4d58563072e171467d8e491b9e02147578d0705d6148c0a5803d118e14c448080c90386005c0be8998802f006c00b8a7d02ae1172064cc1307f2078c1c98c28818b008453e82650ec102b624086dd143a02b446285ed02f21cc408840ad912a122c462409b94fa09740104083882210a2029ca1d0dba1e74041861b0a42044445a871b0e56014a042ca73072629f4010840104c60fc2041c6dd03f2129a031c25b0595017e493889f00c5012e6e785788087108c1b4823c804b3abc53e8e9906f20b2c678838c8043009427c8020806706dc0da847c804b00940108a7d14ee1e3c2bf80390066153201cc82b00bd00ce01c8025036a06dc2f88032807300e40108a770f1e00942bf804b14ee010c2a6404b94f614b450f8138808729f401c8195004229dc012857f03b607640218a7700e60082021ca731256010c24088b7012e15cc52a84ac808729cc0ca878f0f62195c35f891f013220ac02f883d0a4900e653b854d14ee00843c780250afe00e4415805e807320ac0108a7d004a075c0418043009600cc01c802114ee00940eb878f0afe01ec04d403988060fd401080250afe071c197832d0656114401c82f48107008453e802503b2076c01982750be208140c58085004a008453b857f0732020c1254085896e0da4012803514ee0084064857f125615cc52a832f00e6046419582ad081e021447182b681370a7c49583250a81020e52a81f88067100c1f840219b7603246e78d3314ee009453c8033035e304c0bf8cf1016a047c4d588a90afe008404181b914fa06dc0da847d10560b0422083e3086e370c13e893f125639243df8c29041a188c3918ed50e86065423f84b104aa17040cf84b91a0e112451e83cd042222ac14889eb0aee15a406a87a50a5a11bc04d8613193d026e1bc8e9914f6382c1d58e1303c6142c7578a7b1c161674251844d09361fec2cd40838042032401983710106022620183f5078a0cc2041c033004229e40128a77035e15fc51e83fa80f7149c3b840518d5a163a010ceaf14fa00cc04189ff004a114c22480c908fe373c6998dbb182605fc53c8cf1096209542e08a77035e02d408f89ab1152067c25c8d07036a06dc76a8089015a29dc03d852d0106009453c8033036e06d4044882b125629f44ff845308aa113c028864d062a11f405581fb03121c7420183f500420f04177834880f7009453c8033036e06d476a8eaf14fa387c064847f1b9e34cc6dd8c1302fe33c425882550b8229dc0d780b5023e26ac454819f14f6382c1ce81c10b8a052c23e8e490ff60a240628a7b019234cc53b802514f200cc0d78c1302fe33c405a811f1356382c0e0814b1c3e11fc6e78dbb096209542e088a9033e0e742e281b7036a29f423e8e490ff60a241c98c291daa3abc25c8d0700f6001421b88c7134e127404d80ff12020b042a940c59d320de416088350baa3b34220879f07c60f2c11640ad9d320de420182c108fa0fd41d784411c920e4c0d083ab07c630a40088dc3086e10ec4808535093603fc3fd85d508960d92044ca79006600940da81b714e611f41c940838192009453c8033011229cc41580ad0106227c03f802b1c9230a476a8eaf14fa114c224847f1b9e34cc6dd8c1302fe33c425882550b8229dc0d780b5023e26ac454819f0972341c1bc84c90582100c22083f507c606846e1843704fa008474c840f05920eac2ca8e148043227c50f852d105624ac22a844f0afe1fd412c81690c9a045418a82330f8207ec0c1802112ea1e94051408394fa0b0453e837914f603246998a77004a29e401981af182605fc67880b5023e26ac70581c10296)))) (q (q (ReplayFast.packedGroup 6 0x25432140519966041427a8051185102ce3a181ef0e75001652a8005072629cc101811c815b0da41ba84ed06420f9a050c419070e102a002ca55014227d4056847f1b7607cc65984b91a0e002c69982551b9e17042be8e0b14f63a64724839d0166387c0c9849b14fa3abc1bc81430baa33c410e811f135607040a587fb106a0154025824d091e3b2437e87f31c4e264438683e303520012059c6dd07f629f453d8371028600940dc820d0f7e047453940ad91d602866dd81f3196612e4683800b14aa34cc12a86dd1c1629ec74c8e49073a02840878a7c8143373c23f882b0b8229f4757837903de10b41c98a73185202c4082803f05e212ac4d581c10a86026c3fd814b147a03ea04dc49b00b101ae22b806a812b0da453e40898162161447b8a7280ef16dc03b4085913e267203fc3351c923a6403f83b3069e0ecc09883e080ff01643fd814b0fce269200aca3d002901ee50e82450a42129a03bc82b016613540c140759c92373c6dd847f020222a433a822500c101ae0d9806a80df29dc50e86dd052901ae1298059906a154402c4061873a387c27d814b0ff60a244c8806080d3249c44f821880c3389c3f9805280b3015402c856e80a7269c2f38053049a09a402a8590807f0184117402b84e20fb2010c28d06b1004601584b3007d00360068a7d004200441be822b14ee153429f82650ffd00460088a73001a29f40108a7b113e0dac49380d90ffd018e03b807500dd018608284330335016676682b280ab3b3411340539daa0b42025ced50949010e0cf854e807f09cc2a7403d872e153a01cc19f0b8900ae13985c88053268c70a40258c86022200dc07b14ed005e10080208013082c0044011801a008453b854d002206dc0da8136802329f400881430019004e0e784b4802329f4010821514f629dc296892700221e740e48017127e225c3e78809143e004c0c188330142056c42c40178042003400881c914ee1e7453d89270036100453e82150a5a0df444f8809143e210418c86dd0026057428482a30db603b42668069030620cc00180d3075204fc21c844706be0d8418f4011802e00840068a7d14ee0df453d8011047a000411d889f143e1f4a00dca7b14ee14b453e800d06fa00841938a29047a249c44f8270802f29ec53e800d06fa00840b2831a80230df400b826110d100360088a55001a00842b9826708361ffa008ca770021004e36e87430e15004601480250026003453e802105721d84204883704c222ac5248a4f127e0b0415184b706d2005c1fa86dd002214b42c484e1000221043ce8809082620ec3308147060a00e2008c02114fa29e415c800d11561024012802900261d8441b8a49149e12dc1b483f504c2005c36e8a3d07f6004436e8a3d127e22ac50e801b079a00542b884f110c225cc48c84990ffa248c0c388870d2600aa008ce991a66304c0bf8cf1016a047c4d582c1088201ac2b18cfb05d6012c25c8415083e0de47248ed51b9e3abc53d8e0b0a460a2c7098531120200442b4839e802300841a186dd147a0fec6838c1307260cc4614839b0aa60044099816e807303a41af402b821611ba014ca73072629f41b480210802098c1f7402594fa0974010401b947a1b743e780b8802b1b741d14013801a01340108a7d04c610041f8400d804229f40068015003629dc44f82a306d20c6c0158c1302fe008453e802900861104104842b001a004c00a801b113e29dc50f89270a5a057436e82a306d210041bc8e99004a0c6c6998e491daa382470f8eaf0f3a01a41ea84cb091a221401c826101b230a41ee89111356096c2b183970b8a157c348852305d6005a01cc02114fa1d82015c761047a098400b800080530034009889f0a1e29da012c02104ba29f200dc02104c610041f8401594e60e4c0108a7d0571004e0098a7914aa15cc46d8a768027008400d8335001a005453e8a7704ba0c6c6998c1302fe33c405a8043088201ac15389ab0ac633ec0098c2909721b746e78ed5143e14b41b4840106f23a64724822b1d5e10a400b8d07004a0bac09e803100960fe42638242802b008400d8335001a0c6c53e822b08120c9c00a802584720da422240158ec2099400a86b9018615d440b815f0292140a00dca7d004229cc006889f124e03643b040138042227c49380d906d210041f7400d8042021453d800d14aa34cc53c809b073a382c70f8eaf14fa304c0bf822b066a392476a8a7700263a641bc804319e2110405a82a719f601ac4d58563072e17142af86910a460bac00bca790ec2005413280c3064500563b082650535004e36e8a1d001a29ec042802114fa08ac52a8a790ec209940098481012e080c14d86b9018615d40f2881702be1e043d281cb029e14f2009ccf10dba0f3425c8013193e00840068a7d0dba0f344158a1d168e1e7430d81c9048a0a5429084a7017217b431087270e4211dc2758014802729ec1ce8e1f1c16304c0bf80b5023e12c40108085001a295469989ab04b6026c2b183970b8a341c76a8a79066a39246e78eaf14fa06fc67d82eb0a46052c06888c70a62240406481c31332004c0218cb2802b010c21682f8801b29dc2a6800d0042021453d83350f1e1b9401c400d982605fc0108a7d14f602140068cf1096202d41bc8e991a660cd4724809b1d5e12e400a8017193e06fc1538cfb1356) (ReplayFast.packedGroup 6 0xc340c4808f004601b4296802a8043006c53d8371113e249420183f50b9e000200dc6dd14f6287c49287130a9609ec25b86690d4500460048a7b000a004200ac6e50ae618d2004c005009a0022008c93f1056249444b891a801300240028a7d090200a453980b10406025c0088369081e00542b9856a802b00240148a7304060472008c82b07fe0e7470f801108fe373c6dd800914fa15f40f98cb3003210ac69982550b8200a4614810514e633c415389ab115200e400a8005040602c439a857f03f2025c2408eaf1c9206ec046807b193e160401a8cf10042070c320856b0b2e006a01ac70d00c2017c7054029905600141a9401587b60022008c00914fa001421e8a7310560d4a004c82b07fe00240028015002211fc6e78dbb03e632cc25c8d070016006408f823f0b823abc1ce8e1f1c9234cc4d588a90072017c70580610e1a234c0148d33097236ec0088dcf08fe0024757839d1c3e07cc6598d070016006408f823f0b8226ac4548039000a005402f8e0b0dba07e403b8c9f19e201d2014cc29020a33c433a4015905600541ff8d32802b004423f8dcf1b7607cc65984b91a0e002c00c811f047e17040048eaf14fa0e7470f8e49002a004423f8dcf1b7607cc65984b91a0e002c12a85c114fa0de474c882b00123abc0028e49010a30a4082803f095626ac454801711a633c433a40159356382c0e0819302961fec00a401989d200fa00ace9906f2026a008c10f14f9002641583ff073a387c0f986dd14fa0064004847f1b7632cc25c8d07001633c410e811f047e373c2e08011115200e40f7881f0892047410580b10d6a15f4415847306fa07dc1548eaf000a39242018379096e0fd4028841507c6029c38680ab0a5e1f0c27d853f076e02bc0a5803b0ff60a242ea80350a3a010c50e882b0dba24943fa889f002a246c30d87110a9606f40b68029082d010e174807b014500d61ce8e1f1c923a6417a8835029e01540258121091e3b2437e87f31c4e2644705858300d100a64da84ca801302c41be81f70552087c02b835d048e0f24004841d04d60ff409381e880330014539882b06a500460f98cb30021005e6dd8dcf08fe010a002c00514aa037c058839314e500561b880078806028c2224005800a0d1c002808914aa2d1c36e8035000e28f41fd801501660cc41bb83d10299001e01a8dcf1b76022452a8d3303e632cc00c8c9f020208bc25589ab115211fc25c8d07001609542e085811d5e392470f839d0072001c356806511a61c3427d814b0ff60a2402987f31c4e138c014400794fa0da400281f3003207bc0448035008a02c452a8017000e26e43fa8925193e2d1c65985811a66040411784ab135611fc6dd84b91a0e002c12a8dcf0b82387c454839d007220ac7578a4f14923924232800119e219d4469870d09f6052c3fd828900a61fcc713802901fe24044cc8cc5198e1a9436284c1053e0e941f540178032022452a803508fe36ec0f98cb30972341c0058d3304aa373c2e08e1f193e040411784ab135622a41ce80391d5e024a003c2f1105628745278a49168e24943fa864f06761f24188847b10f214ac46580f9098205ec3628017000d024e69984b91a0e382c6788074808b0e4c5394035811229540028a7d0dba293c5248b4703de10840498a3d002a02cc1bb896112c617a425d83ed07fa101c41b80b90162207c35a811d041600d40448b470126001400a8963014100d653e80a7017a01141558035061502f6053835d05fa11b43c28341150e0a0408940b98dba28f41fd8a73017a1efc4a184d1034e1d4c273869f0d1218c43a0874703ea24640c382ed124226dc3684093800a29f412386dd143a2d1c05c837707020dfc1ec80c306ba09e4049830081870e4c53940b9817229f421083ed083a101c1fe8a5503de02c440f86b5023a0d7410580a701220114236834105062a1a05cc39314e5010e3868042811307bc52a8b471492293c36e89f506da058c4158a7d016602e41fd893f053e0cc41af83c5139a022205cc005003227d40b18a7d14aa0db436e846108e60aa40fb81ef096e100c1fa8415083e02e453980b10d6a029c055853f0076028c00082e8817b29cc0f682290ea50226124847311ae0f0c39b86310d261a84490808905e102ce311865701661efc29440b98f7e199c1c14019803200143a1806e80330064002861b143a1b7402ec79d040d006600289c30299004669989ab19e2161a002c011000a295449280df1056227c05e401183e632cc25c8d07001600144928dbb03de100c52a8b47143e1b746998255016a373c23f882b085a15f405e85c100a20bc410484ab135622a453e8eaf06d20fd40088005168e29f41bc83691d5e287c05a8dcf1b762954699857d03e610b40288209095626ac45481ef124a20ac05e82f1196612e4683800b04aa11fc2e086dd1d32392400c86dd143e27d432b80e30a9602e426d401999e21c4c33a88d30e1a010c1cd80248023000411d8cf10cea234c38682b106f23a64724847f09f6004424d85d508060fc41b483f5000201740f78b47124a20ac05e85d305e21b7452a8e1f008627d422481df0cae0ebc01d87af0d221fec41a8055009609342478ec90dfa1fcc71389911c12006416d82dd01e60e4c36640439c3e13ec021809b0ff6052c22b8e09132502e63348304816b)) (q (ReplayFast.packedGroup 6 0x3e3118a7309e6219409189470ef2194c24f82f3028e0fda005c00903e6001431184a1032a1b5c0018a7d017e07bc1788403085a20ac00580070c3e195c35f891f01320a941aa85250022007c186400b867229cc27986a7054a251c384889d10d621f40c24007803a000a002c009000629f415c81ef017e07cc0028a7b143e100c21683690e3a00bc41583f504ea001c005800514f60aec004400b94e60f1c005864b060a249434d400b800208ec0094007800629f41b4871d04ea100c1fa82b9105600bc0028a7b143e002405f81ef05e2002c1e3800f14f614ac50f878d04a2001c04e84f10c1a19ac33786710eda19b4441850d10f2141a007c0010476004a005c42d02320022003c78d09de19ac04e40058012000c53e82b908fe36ec75781f3017e07bc1788dcf097232cc2b980071c3e0a941ce882b000a341c0058403085a0da41bc83f5001e0d544718a55002a327c0e98051045e05d411f85c10032000c53e80bf03de0bc40048a55002a100c1b485730dae1d1401083990236005a010c4290f1e149c0b888d908a1006614f8641070630a44d78065042e22a401c801914aa0e640a6811b12da0b3c49440199d3224ac00c80011096009c3b7401988fe36ec6e78e0b038201ac71389910e1a15246788998802f2954167840d0979003e53984f3128e11643f140078012000c05f81ef05e2003c36b841b000d003e00485730cb6000c53e81ef00f2151c2f8840307e1002600180bf044600cc0018a7d017e037c004800f14f6100c1b483f5000208ec18c401394f6249444f855b0d86168c1c8400f8012000c05f82230afe037c53e81f303de0bc400781950c460e6c32b86bf123e02641528403055e10b41b483f5083e10540088a730d6a0d544d8401189e6251c35382f3113a0924410400f8006002405f82230afe037c53e82b903de0bc4152882b08060abc1b4819707e20fd413a841f082a004435a8355014e001c048853311c6060404c814905f611441b78049143a003c150873712da25c429c40118006100c53e836907ea02fc41581ef05e229cc279894709320a7c29b8350801f01240538355054a0ce448f874f118a013c0318a87024a21f407288f908bd002600180bf044615fc0f981ef05e2002453d800f0c261d0c10786650a35003e53e800f106e100c1f8400f8012000c53e82b903e602fc0f782f10035002600180bf044615fc06f8a7d03e607bc1788339054a00240ca84cb0c4604a41cd86bf123e0264181801114e614941498041002603ca004c003017e29f415c882b054a037c111857f0e3e003c00486b504160d5420182af06d20fd420a80a71362024404c83950292005c23d84af05ea07141da8220802f1cdc3a783b700de0bd2004c003017e20ac06f82230afe07bc1788a7309e6251c21687e3053e21e40048a1901cd0046279842d05f1003e00180bf1056088c2bf80df147a24fc1fd842d0509002653984f30f7e1b743a2807101d614dc3338511146e0042002c003003a01cc5394003800620ac1ff4003800a102402381ef03e6000c05880b70b0a02ec53984f3128e29f44158817047a0f1424c862f02a229cc3df80d70c460be44a786a68007003c50e80050812011c41580190012000c007822314fa005c5394019843616a42d287d9048a069200bca1d000a0d1415a80470c6e07bc41587610472064404a823d003201f401b80f3002e0b8200cc2970ba2186c50e89c300f6137402e892b1166021c09f8964802f118c1ab400f816a003c216800500120d140238017106e24ac10d400f800a00b469981f3196630a401f8a73020a05d44d585630162037c25c8d07023a082c106800f0d6a00246e781911d32000c7058e4919e219d446980310a4629f40568543093600141b4823d082a02c415a834503de011c0408191000e029c03f8eae800f28f41cd83fb0049000e00280070006227c41b805a800f1d8453e400394e6001400180b1056a12440034003800a002400180b5113e011c1a2842d002e20dc02d400394e60014004834503de011c05880810a5a08e450f80df056a0254434823d00021f44339871314fa020c41b892504ee061400184dd0711005e13f882b10fa1f92003c409008e1dbc0f785d1071e001c06f80b70176022a004c82b001229ec44f805a802328bc2f14009800a002412e8a7c8013002453980b114f629f406f80108013002453d8a1f10120724296811705b1002653980b101be002453e8a7b002300141b4889f047a0a8c000400980120c9c53d4009802234cc53e800508020de474c802d03e632cc614803f023e26ac2b186dd0972341c70f810514f6227c50f8e091c9233c433a88d30a4600f424d8eaf00b21fec3488009013e1ebc15181068023001453980b1001f0db40334009885e14b43e84005800a002418d8a7a800b003c002800914f6249444f882b0182037a007c0050012008436e8a7b113e287c302882b124a08640118dbb1a6607cc65984b91a0e002c12a8019023e26ac0078085185204140088e49002e234c6788674802f3a6453e83791d5e36ec118810f002d008e53d8925086a07e44b180a9027500860088a7d001229ec44f8925000a07cc0f782191056161428f891b044623441788361036a06dc01084730dba29ec1b88a1f032a188c32b81d513ee0264070877f0b16) (q (ReplayFast.packedGroup 3 0x29e4372800114f2295427f8a788003000c0008a7d04da0662000c1f3000602fc0f782f114fa0024002837d000e29ec201842d07ea003c250800b14e6093c000823b0631003e0018005017e29f41be840307ea132441b81f3000e29ec15c81ef05e2287c44f801b0612004a003ca7d000a000c0198142800b00240018a7d03e602fc0f782f1000a12840038a7b080610b41b4871d005e0fd413a800b14e60f1c000823b0631002e052809f09e62194095876907a5001e00481f3000a12840018a7d017e07bc178800b000e002c00281410011001e201842d06d21c741fa8275051e003c003861f0d7e000404c82d308e9) (ReplayFast.packedGroup 0 0x53b800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804400800a000008080002000000004000820008000000010240000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804400800a000008080002000000004000820008000000010240000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804400800a000008080002000000004000820008000000010240000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 45, 52, 87, 101, 107, 122, 157, 175, 183, 205, 207, 219, 230, 234, 243] 0x804400800a000008080002000000004000820008000000010240000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
