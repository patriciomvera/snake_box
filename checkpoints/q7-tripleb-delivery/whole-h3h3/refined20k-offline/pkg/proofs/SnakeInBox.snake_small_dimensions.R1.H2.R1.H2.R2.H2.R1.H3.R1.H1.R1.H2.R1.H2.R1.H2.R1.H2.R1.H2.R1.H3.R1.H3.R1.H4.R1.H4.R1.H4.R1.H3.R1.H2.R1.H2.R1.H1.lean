import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca19431845) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xcb58f240)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762744d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x128820)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xee1cc33863)) (.fork (leaf 0x1722a453889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2644a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12581a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3783f) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbc5712e0)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c868))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf25dd256)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc678af)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb355f2bc)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744d895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xeadce252)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3544a855)) (.fork (leaf 0x108a0f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba36c4e89b)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdfdb824c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xc3d802fe)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x15222414809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfb5ef25c)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce19c31827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1941a825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xcf597242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe75c738c)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be33c4f88f)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc05792f0)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be27c4d897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12d82a)) (leaf 0x10d1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a228448889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd65a5348)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11b806)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2844e81d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xee5d53a8)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61dc39863) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec578ab)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722844c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe2dbe24e)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc758730c)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f899) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12f8ae)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1a433827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x14227c1081f)) (.fork (leaf 0x16629451883) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c72869)) (.fork (leaf 0x11718d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcd593242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ba36c6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe65c5388)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc4087f)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e638c698b3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x12622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11d80a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf45e1258)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b435865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x14224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd4da2246)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2844e88d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xecdd2254)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1d439863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3945a8a5)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x14585a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11f88e)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844f89d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfc5f13e0)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1b435863) (leaf 0x131832))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3946686d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x140850))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd159b244)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21d42a835) (leaf 0x138840))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb155b2b4)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1298a2)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ea35469895)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17e2dc4f897)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144858))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12689c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d2394628a5)) (.fork (leaf 0x19224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11e88c)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xf8dea25a)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1b23542c855)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f63d479873)) (.fork (leaf 0x1a625c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd85a9248)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021f43a86d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb956b236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x85)) (.fork (leaf 0x17a2744681d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf05d9256)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe3dc024e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2344580d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x120890)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xff5f725e)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca1b432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x121812)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ba36c668cb)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe5dc4250)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x1622a452889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdb5af24a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ce394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b846))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12c8a8)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c66891)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x123896)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1dc39857) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb4561234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17a2744d81d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12a824)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c63857)) (.fork (leaf 0x1021c437831) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f636c5d89b)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea15429845) (leaf 0xe05b924c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xc4d82302)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227c4e899) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfbdf025c)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x122894)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe7dc838e)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1de1bc3582f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17a2d44e895)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdd5b3364)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11620c05803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf7de825a)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 4 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3d479873)) (.fork (leaf 0x340580a012223846010) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x124898)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e42c839) (leaf 0x13a844))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023f460881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12b826)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe618c29833) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe35bf24e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1541a815)) (.fork (leaf 0x1822844f891) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfedf625e)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xda19416825)) (.fork (leaf 0x1662ac51883) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xce595242)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d439855) (leaf 0x1378be))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17627c4d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe6dc638a)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ba3344e88d)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdc5b1360)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e639471863)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbf57723a)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2844f897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf55e3258)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234467851)) (.fork (leaf 0xe21b43582d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a224446889) (leaf 0x141852))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd5da4246)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb6565234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1422744681d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeddd4254)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c5b8a7)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422644a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12781e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1962ac45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc6d8623e)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xfcdf23e2)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca29451825) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15e27c4780f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd1d9c336)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb255d2b8)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe9dcc252)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba35462855)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee35c5b897)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148689288))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213425845) (leaf 0xc357f23c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12e8ac)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635469893)) (.fork (leaf 0xe21b42682d) (leaf 0x133836))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac32863)) (.fork (leaf 0x15229c52889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd95ab248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643484))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba56d236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x87)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf15db256)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1368bc))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ea3946a8c5)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe45c124e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xca58d240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd219431825) (leaf 0xffdf825e)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ca19431825) (leaf 0x130830))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcbd9031e)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b62744d893) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1288a0)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e635469893)) (.fork (leaf 0x1da1b42682d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c440871)) (.fork (leaf 0x1d22a453889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12589a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbcd722e2)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x6704e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12c828)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x106605262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x123816)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11a804)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeb5cf252)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437851) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c4f89b)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xc4581300)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfb5ef3dc)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x122814)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc32835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe7dc8250)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de33c5788f)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdd5b324a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc0d7a2f2)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e25c4781f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf75e725a)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a22c448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x124818)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43b839) (leaf 0x12363f272))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb7d68236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xeedd63aa)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1722dc5a8b3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe2dbe37a)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc7d8830e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4c821) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfe5f525e)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ce1a433827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x7a0d416825)) (.fork (leaf 0x15629c51883) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcdd94242)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439835) (leaf 0x13783e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b62744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x17a2b44e88d)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdc5b124a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e6394718a3)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11d88a)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf4de2258)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c234467891)) (.fork (leaf 0xe21b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de39c5786f)) (.fork (leaf 0x16224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd55a3246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1cc2b837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xed5d3254)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61dc3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c578a7)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe0dba372)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15626c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc658523e)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844f89d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfcdf225c)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3184b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd1d9c244)) (leaf 0x3703e0600b91682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d432855) (leaf 0x1388c0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb1d5c2b6)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149862))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe95cb252)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1be35c4f897)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea39462865)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc2d7e23c)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10218428821) (leaf 0xf95eb25a)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16626c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd8daa248)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023846f8a1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643274))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7)) (.fork (leaf 0x1ba2744681d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf0dda256)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13683c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da394668c5)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe3dc037e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xff5f73ec)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1422741081d)) (.fork (leaf 0x15629451883) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c728a9)) (.fork (leaf 0x10e18d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x121892)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1be36c678cb)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe65c5250)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a452889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce39471863)) (.fork (leaf 0x20220438861) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbdd742e6)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x79072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf3de0258)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c678af)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd45a1246)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc33857) (leaf 0x139842))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb4d62234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2844e895) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12a8a4)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c428831) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da394568a5)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x11f80e)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xba1340e80d)) (.fork (leaf 0x14227c4e891) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfbdf03de)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xd219c32829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x13e23c4580f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd0d9a244)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4d81b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x129822)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1de1bc3384f) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba3544e895)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12681c)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x15224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e80c)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12620c09803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf85e925a)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63d4798b3)) (.fork (leaf 0x12e25449883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x104a07) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb8d6a236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12b8a6)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc31853) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe35bf37c)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x120810)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfedf63ea)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x15a29416825)) (.fork (leaf 0x1c62cc51883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xced96242)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b627c4d893) (leaf 0x148860))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe75c7250)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17e2bc4f88f)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdcdb224a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbfd782ee)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x640a813024043084)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf5de4258)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 7 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b435865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de33c5786f)) (.fork (leaf 0x16228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd5da4346)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ba2f45089d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee5d5254)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc31833) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1622bc568ab)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722644a889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe25bd24e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc758723e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f899) (leaf 0x150870))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12f82e)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23bc738af)) (.fork (leaf 0x19e27c4780f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd259d338)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xea1942a835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb2d5e2ba)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x10ea1b)) (.fork (leaf 0x1422744d895) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xea5cd252)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa3144a855)) (.fork (leaf 0x10716f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x14227c4e89b)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc357f2fc)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1322240c809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfadee25c)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b635469853)) (.fork (leaf 0xda1942682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde1ac33863)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63dc79873)) (.fork (leaf 0x13a2644a893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd9dac248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021fc3b83f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbbd702de)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x4e01c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf1ddc256)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f636c6589b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de39c678c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2744d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe45c1380)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422744c821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xffdf83ee)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21bc19844eb8b8e26fa274c2d10635139e31a88d10c2113964e0868914d61a0a1fdc3e707f625d427044e3820e042419144e18f1a241447044df86be0d7418d44dd937e0f0404180da89b70d6c1ac831a89b30ccc19c832289af38dc7234411882232ca26ac4111961134e2088cae89a3104465644cf882232aa1ecc3d9179d13361ec8bcc89970f645e544c987b22f22263c3d9178d0f8e1f18bc089870f8c5df44c187c62ef225fc3e3177512f61f18bb887db0fb45d144b987da2e8225bc3ed173d12d61f68b9c89670fb45cd44b180162e4a254c4091679126e2048b3a8913102459c446788122cda232c175163510062008b0a88c71004584440388062bf2205c40315f50f96576840b07ca2b7a22fc40b15b511764de87a688b326e428244579372140a22ac595133a1cda227c9c108a610f63178686885f270c22482b9064910a62fa85f713a5014e029804f00a2175c3b289c0882f1e2c48287bc882b0d842a4883d0a79104e6628cc705770aec4e14411994e00046544405830227021ffc08300f10176182805d06190aae1a883a305560e721fecb13011e2c521f6cb9706ce2e621f1cbb50c762eda1edcba5141e2e9a1eccbc3070e2f120bbcb8317022d5c5038b5881cf039c5b6400b80162df45b683d700160fd42048b7d02ee2cb459e8b4f001610240ba8b7d02ee2dfc5b28b6716ae2d645a58b3b08222caa1ebcb41140a2d0a0bbcb6d164627e4592400b882605dc2048b3f07ea2cc42028b2108022c441ed83d907c60fb41fe83d7001639147218aa08017002c55743d787ae2af21fec3fd158d0fb61f68ad487c70f8c57243d987b22bd21edc3ff160505de20483f502ea10042018b5316aa2d0c59e8b2d165e2c9458e8b0b15fa10541f283db15ba2b7c56c8acd02ee2b2a20acaed0b9e2ba2209c40907ea05d45b48b6b16ae2d642068b4f167a2cbc208cb1b162627cc58a440d96b22d5c5a08a011685102e2058ac906962b2a205c3db15991026599837316690fd60ba8405163d05d6204840b07ea0f941ed8aef15e22ba456e8adf15b22b340ba8aca8817100c57f440988022c32202c40508060ffc580440588022c3a201caf700062be2200cb0506c22c1a1ffc3d907ea2bca1ecc3e307b22b8a1f1c3ed07c62b4a1f6c3fd07da2b121fec3fd07fe390c7208a9e87ff002c55643fd87ae2aea1fac3d907ca2b821ecc3e307b22b421f1c3ed07c62b0a1f6c3ed07ea390471f8a9c87eb002c55543ed87ae2ae21f2c3d907b62b3a1ecc3e307b22b021f1c3e307ca38fc71e8a9a87cb002c55443e387ae2ada1edc3d9157e0f6c1f18e3b1c722a5a1f1c00b15490f6e1eb8ab287b30f641ed8e3d1c762a621edc00b154d0f6655a83d793762ac2005c9b7154500260048a4900150f560048a4700150f1e0048a4500150e4e0048a4300150e260048a3b0015001e0048a250015001600289e3000d0e1e00289e1000d0dce00289df000d000e00289dd000d000600089db00050d9e00089d900050d8600089d700050d2e00089d500050cc64de89b9139d0c8e4dd89b713990c7e4dc89bd13950c6e4db89bb13910c6600589b500110c5e00589b300110c0e4d7800a85d726b400542e79352002a172c98d00150b8645d800a85bf22e400542dd8f76001a16ac7b9000d0b1e3db8006858b1ec400342c38f5e001a160c7ad000d0afe3d58006857b1dfc00142b18efa000a152c77b00050a763bb8002852f1dc400542958c9e001a149c64d000d0a463258006851f1924003428d8c8e001a145c643000d0a2631f8006850f183c00142858c1a000a141c60900050a062ba800684f715c400342578ade001a117c56b000d08862b480068423159c00341ef8a76000a0f5c531000d07a6297800683cb14b400341dd8a56001a0ebc529000d074629280068347148c003419389da000a0c7c4eb000505f6274800282f7139c001417989ca000a0bbc4e3000505d6270800282e3001c26f800482df001c26e800482d7001c26d800482bb001c26c800482af001c26b800482ab001c26a800482a7000c269800082a3000c2688000829f000c2678000829b000c26680008297000c26580008293000c2648000828f0024263800a8283130c004413f8982002209dc4bf001104d625980088267119c004412588ca0022091c463001104861ec8008823f0b1c002411d858a001208dc2c30009044e160800482230afc002410b857a001207ec297000103e614a800081ef0a3c00040f5851a000206bc2850011032e1418008818b0a0400440c382ae0012057c155000902b60a980048157054400240a9829e0012053c14d000902960a580048147052400240a18242000204fc11f000101fe057800480ef02b4002407581560012039c0a9000901c6053800480df0294002406d81460012035c0a1000901a604f800480cf01dc000406580e60002031c07100010186037800480bf01ac002405d80d2001202dc067000901660328004809b018c002404780c20012021c05f000900ae02e8004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2e040bb840301722e2c5c085ed1705100e4df810f16da2dc45ae840307af2d042cc8b4281731dfc2448b6d07ae12245b6879f0efe02e42018b5f168a119c30283fd08c6102c3b4845f15ae27a456c479f89122db43bf89bf16b22d7405c840287af2d5c5ae83d7080502e65a080b916851e7613882468f330b5c16c831a8f2f26fc3a0854f09e11e4e4408a85110d1e46601869318091e2e1f5831a887b2704346843c8513270427282890d220cc23b4c76915d512262448b748eab1d5470547898eaa38223bfc48916ed0ff61fe8b168c0b1814593477d832a1a844e0477b8076018418346818d0227023bcc1f7142207ea3bbcd190676346a384cc510e12314a3b9cd5910e2356a3b8c89d0c8e220c3e3831e8edb0c1408d83068c3b0b6c44145d38d3e06b419880050645172e646876b1915167e62f8c511446314a291c9bf01b627f406c450780020d4438b445388a6270a212c30d13ce0c220c3c187138110762128a2d083913be4df80e313ce037a258c24d0485126e2b0852288cb267c283440d84a608f2204c253047a0fd60ea81d306350fb62b085d687c7174c4e343db938218e433643d9827209740af43a58c32187412e803102bd0cae19589c282eb0d2c27740e7907a20e418f40c7874a0e844e8400b87b61db41ec83e308022ecc1f6849b08ca002c0ba83f508122e4c5c08b95168210340738b4316822e0c5c08b13162a031c2cf89be81cf2c6c59780e716862e0c2e58b2481cf2cf45958b3b16a22d940738b7888cb11945a584b102ee2d8224dc4b102ee126c5b28b7b00162e523b6cbd117b50f6e5f68beb0eda0f6c5ee476d88022ebc26184cd09732f445ec440189721db42448b7b0802126c5b3476d972212245ba8b6d171e2e0c5048b80891310045b18b61081a100e1f28b4688030f942328b4c87cb12243b687710802100c3b483e48ee30ff458c476d8c0a2ca23b4c9c30ed22ba428e8ae68ed32704574805715cd1d9e64c800719351d7e669800519a91d6667082db19c51d5e6c183d31b09110e6ed84431bb91d5670384971c091d4e71383d51c5112a671780091c61126e2328b51095218141fa8b2c88cb126c3a983fd08c91d4e3028b2a8ea318e43ad86fa8e9f271c2a98531129d18165918563164917fe5c08b830c0a17fc19845338c721d6c2994743810a01e2398c351053e0e0a393c9c712ae256442885528e330c0417f83828e2f0acc16b82988dab271c41d86e48af3152c36a44f38af213cc27746839086151c29e45778aee15e418f434f91c629f44724289938219b41448682868b0d3c1a283228e23025c191470b938e253c5458956890312044e347078b2a1c063b085d682270e54089839a8def10e40b0449792ce125c4e346ed8bb61a14374c5e706611b964b188c112b11b76215843513a11b6e3a08743137e00f406e46d7938a10e420f45c58b8a26fa369c9f503f11b3610a813103f51b2601e80e48d83138c191803901c91ae624c821903ed0d0e215834306191ac60dc80788d5702ec05e831a8d4f0fe41fb831a8d4710b421b89d08d1f270c1e9832e85b7271416d89c28d0b176c10885d68cff13641834603842e0c8a300c08d01b517f6300860313a517ee48389031202241419885fb0bfa274a33ecdc11212370a33dc87710f20cc233cc4d9065919ce4448a65111519b633f89c08c9f27142128a2f083d193613a823e8ae712ac2b94181933a214c2cd8880814b27044e1860908a2060c192818102220294191453190a614c2325c6bd0d7619263e2831e8c8f21443e288828b07160c42988828c8b1a1c527868486530ca44e145d991621762321cc09183d1746628821b18a517364df85cd0ba21712320c9c507de1124313463f925618a2225c9c507de112c313463d8eca156c362856a8c57186430845d98eda1762314c9c5083a28f4210444f88a2113a313c41d13890e4e6f783931be1189650f823c8c2b35641d48d5a8a771d1429d447f86a611fa309c3530901183e69b8d448c1b363c1c48d908c0f3844303460b87de11ea304c9c308a20ca21e3c3c71c35181e1e38e188bef240c48089d287a70f4c4e145f58afa1702290c6530c6a14822ecc997136117564be897713a5174e2428a1d08f517262e485dc8b9f08fc50d823a8b93293c2ef45a7933225f43b189b08b4316842d385dc8b8f15dc29e45c38c420cc22ddc4950b6b06ec24045b18d6218422d6c495090115a64c485688b5716244ce88868b47060c4e245758caa1d4c34786868307270422881828ae706ec24343c79c2a0f1c70b45718c7223ca2b7c7650ad515b636486c7063d15ae4c185698c721bca2b3c5a30b5e17722b2c5d714be17622a9c6c50d860c7a2a0c9bf0e8a15ec2df453f839e08ea0c4c189138114ee3a781c104790a3613d828d066114e633f8a6f0d01149e4df87450a4d14de3c7896311bd14ce35f89830de514c6428831e8a5f270c1968a2b06510cb619689c28a5b1afc4e3452b84ea0912294c47f138d149e4df889d0b1216fa292c2cf05960c6a274c2d309d1148e4c286f28a430d9c35b86170c21147e4b489508a37093c0e082408a33270431a867e8a2f06d41224515874e0e8c19145118ca6139a0c1c1831381143e4e3895f12ee142e4e38957151e254a282c1d30475140e4c089c689e3170c4df44ed90da)) (q (ReplayFast.packedGroup 6 0x227c2fb4899887200f4182488d863e21640ba488b8c621bea43fc5630132175a43cc73f10ef195439b487588a61eba439c8c7083d21c64e384ab07c521b64e384ab0b75217e2aa85e50bc5217627a817490b3197c32e831e90ab09bc123444b88962702426c65b0cb20c7a421c5550e1a1bd227bc4f702e9050e0a181269083088413d85dc906f25d43c788e090671964315482f937e15342f284f0905b16544df88970a9a17943a284f09057230c462831e90531e143c046f98aaa1c140cec6fd14da1be20cbc197033a1452413c905104b241c1984191832200ec3ba482393ea0e02410c495092e12da3c5c3e90f1518064df825d0c01207e14f8298903b271c24a81c90901206e24a808506f516ee2dd89c690330a8414c4817831a06441914815811a0dea358c09b01021ac2409c25d0256057a2c6c58d0911204646488cb063d071e0e3812b03e51f3644c8895112e26fc21c803d060d0af615282bd11e51f2e30a8d608f933474698475999e634222e5c5cb0eb11f0e62b8c6a8f83315c63847bf8e3a31023d4cc2d18811dbe6168c468ba7174c60f44b389662fea267cbe117f512fe2598bf488c72f845fa44138826118c25f84cf1979104e2098cf488c71da423187cd19051da63aa87cb18d91d563a987c918b11d4e38e87c318851c7638e87c1185d1c762e987bf1841174e26387691815131e25984c717ed0ffe1b0801309b60ffa259c4bd09662f8a016c00f001a0d2c0278525005901e61b080bb0106073403c45b18d3206942e945098cba23141b386350c3616c226bc76f0a1113364d087a888c3268438e41b388c206ca1f2c3e50999102e1f28b7108161d4c5c444bd87ca12f426b8b7287270e4c3aa478987261e223abc7570f11203e6de8dcc901b36fc6e5480b9b7a372a404cda51b65201e6d28db0900b35cc26948039aae359a400cd551acd1ffe6ab8d648ffb35546b247fb9a6e351a3fccd151a511fde68b8d288feb345c69547f3899633fa208cc7708211fbe63c84108fdb313c63147e7989a318a3f2cc4f18c91f8e6138c388017002c60b47e180163052266cb7109790f9626683e5169113365a28b5e8887387c22144c39c3a110a25cce1d1c4502e605c8bfe88bf02e45fe400b8172002c600440188be2f9205cc7e10972133426180b908022ec23f0c45f17d11f6e22f8be68887388422143c79c260f1a3aace030ea91e2670087548ecf37fc3c4475f9bfa1e221c9cdd907251d5e6eb83928c0b374c30244d59ba21352269cd8109a513466bf84d08c1b35f430687571b1118363068d948997330c26544c999821322260ccbf09811d6665d84be8827133c3ac875f1972104c664475f8ebe335a3acc75919c910466448410896b321c25a4467990a119a2e5cc8108c5133e3e684cf0ece31fc2e58c8e8ecf1d9c64e47cd98d21f2e62a87c9987e1f0e61587c1983a1efe603876997e6131e2598bde897b2e1c20544b38ea61da426384bd17522e14259476997a22f4a3a9cb6f09af2d145ad43fd95b20ff2254cad707f9110e22184a90ea638b2254c4a91c69110e26b84430ea638aa221c4a91c650e4e1c98ded0886378a1c9c3931bed18163028deb08863782302c3931be9135626a8de90886377a26ac3931be5134e26987571b19134e3068d9889a313443ab8d8a89a318346cb44cb899613442098cd089a31d7c66f44cb8eb233b2264c4c90996104c66744cb8ebe3372264c75919d5130626084c908263332264c75f19b513063ac8ce8897f12fc2608413199513063af8cd8897f1d646734411882212fc2e58c96897f1d9c65244b589aa12d42e58c94896b1d9c651446789a6119c2e58c9288cf1d9c650446389a2118c2e58c9088c71d9c64f445f88be132c05c8bad0981117e5e88bd68817102c26484bf096a2eaa205cbd117a90ff6233860507fa118c205845f0ed11ade6f284531bcd150e465861b0d6e184229ac0030d3e10a42868534884310844e2453d86c2150c29e471786c2020403c46d380021c5a341c3610d051b3610a81310da61b32279c34b09e518ae1b3862a8dcb0d8404d80788d630d8435845fd8dca271a2fdc901120617f42fd45d986c2020c1aa8078801300242ec45c786c2171a2d3c0090b4d09f63b5827c8a2f093c28b4417800a105a3dec9c712ca23244a844e786ce139a288c3670a211eee34c81a517062e042f985ed0ba604544df441d883a27123a1c0bf06c202641aa81bf0e8510562cd86b308291ee61cf89f7073117064df85c114ae13aa3dbc88314c6222a3bac1611416058a290c8d10a4115d62ba89c081630dcc05846898d122702241c483138d11ee23d89c6890b12144e34007800e1dd2343c68713811e060008780897700143de43d587aa12ea06fc0df137d16fe2df89be8f6b17044df429980020a62093c367024d0f761c483dc8ca30e1c32847b386c201e206cc0d9137d038e07189be81b7036c4df40dd81ba26fa070c0e1137d1ec61a5802c830b06144e042c9800a0b220acc38702b1107e20f89c48847108c4e247af88422712308c3670c210c9e19389c28f5b0f544d5432f865e270a3d5c32513851e9e4a989c68f4b255c4e347a3801226c23cfc94f138d1dfe4ac89c6898b25544e344b792a2271a23ec47d138d12261b0853c8807002426240b9896e02e45c58b8d1706) (q (ReplayFast.packedGroup 6 0x167c61e8c44935b225441d89ad0c8e0c7a53ec24313fe08ea53ac8c114e7209c47d4a29908e22ac3c9432993860cac514832890330acc1a8881894df03043d84a67853e0c3a532c31b0d561ec2205c40b0cf60cc2531c897110513ce32b84f2944f02fc530430784a605820d5c309144e0c1a0d3c1a703562742530c0990f65297e05980b506351dee1de89d08edb1db43bd832294b30f0c4434a5793c636b252ac4510809294e32388830f8e15b2528c2a306451676513837e8b3716742cd831e949f0e6c514839893e30e0c4f8837c94930f04046837e8c1301543044a4785760ae4522c8fd14d623da50cc9c11432060e4e189c10096114419480610305290e3a0854f0b7d28ae21c8a2a94770ca41968453057623ca51ac8870d1d28c64708a6711cd28b635f898312b50ebe00183af064528ae01e815e8cff0b3433f4a258ac60274299482387a2208c1ca85630a6523263d0878084b725944ad4117937e045c12d80d8905323244144a1f825609740f94a1d8b12286e44e8882943301540524a1387822262414c7c5105128460d381ab018d099613281f2941f00e4183497f863e20444bf45278ed61bea27fc9bf09fe149a506c8c11302256a2c7c58f115928264c1879e940f036c03780dc940b300c60281a5035a0c8a411c3d1013a0e52398c351053e208c39846e98bca1ba2500c15f015205822efc5db14b2177a4fec1f3015607da09ec2a3061904a6094813d024d0ade1a882b7103d21e63b0887893f3246c16687ae80af015c4e149f780ea01bc0f849f3826e00d40af49a3938e27cc1fc89a30d4d27ce4e38495090612140e284da9347136c40e410f82ee12f40878b6c86f3268c1bc49a5811a273424f89a394660dea475c35311a312541bd46b7902220a2254c4a9134626946938d351a4223aa200c6b717e227045ee893b08022fe46064805895223423edc9a31009135625484d48c1b268c30645cb8d6e1f6a209c8ef0b950ff635b88ef07fa104c68744c191de13023aac6b707fa1d5463844c991de13223f9c8ef0fe5117e35b845e93db1adc20044b387fa1adc25940b98d6e02e23dfc6b707fa1efa3a9c6b707fa1d4a25fc3fd0d6e12fa3b4c6b707fa1da24f4c3fd0d6e1d5463545d38d6e0ff42e944c78d6e0ff426344bd8d6e0ff425e41778d6e0ff40bb471d8d6e0ff438e8c468fc7002c3f1475789521d5a1c9c4a907251e2625487888c0b12a43024809934a2022403c9a5100d13464d184d089a7268c6ba84d293cf26946d049e3934a368a0a2c145024d2786138851680b7057c02d81648ddb057428686ec93bf1aec35e89c10eb618e415e831f10b205f41ed49dd84a6057a4edc8a30f59037e07089e501bd27664c1894d92c625324ebc3ad13ab047419149cf8066036a1d8cc510452314a1d6c3ad076227424e6c08d093e0de24e5c9c70d7e26143cf45b5938e12ac2da49c9930618e437d49bd970617b45c049bb9182209c47249b984de090a120c271016e09024dbc3fd0d6e131c32185d30f222fc24dac439083e28fc3d749b384a609124d8c25d01b526be19a833713a126b63e38895110518064df803d07821802493c49f124d26ae13782449353270c3bb8d2488870f1c3af86070885269e37a8a730de5014e02987b08fc31d1404689be80171adc3f0800b12762fba005c45f001526966cd88c71b391ade5d28139174d12a635b89c487fb12a402083fc934735e41e18d768887389422149a18b1e156c2444921816e09d449044278892109a4cfc5930a2613da4ccc9bf017a094c01880da808b1e445ee402f808a00bc3d8464d816e19324c8c3d311560e7a4c7c5930a2605d2087cb83021e2e024aac95511f5263602889c292ff1e1446f49798b1e164c18f4977809e25c601887b092db17740d185d692cf26fc2f384fd116e257e52a87b48bd717a42f589d2916f22dc4df49598bca15542f049578bca15542ee45c78ab6171a29cc2750b9d0ad615a8298812714e44e0407b812601ea4aac2c511e517c62f885ef13a5254e129823e929f2714219841e91d734cc6a18d5111d5253646087a692971a341984927811a249a4a2c63b0df5102e628871318a50f963c88bf108c505de1f281770815250e690894199ee3432352cc030d4a301202cc0df00b2036a49dcc03032a30121d9cd590766356a149c9c10c5e23ec1498686926b36a46db49338e2a0cc20e8c9c107b618e40e8493198061a7c602492f985230c2148c9c10c5a1a1c14886fc925b270431686fb05221a1a494c2210661249e09b81f28cf7314438a8c52839b356433d8d5a8397072c0e6831a924706f40df831a9243094c11f491f98061a6460241d183a21a1a475c8030f9620146b7880709a223aa48ec5630729222e381888a822b2e0c5c0811502320c8a48cc611063d24566a88d6080f701ec3d948ef996a0aa465b453f84e214fa475c80b1b4623446d688db9b72371a468c7570c0a0f1c3af84b90c0e130a326c2530c99233e3828330919b09dc4e848bf8ca6195c18f48bd98623112147c8df051e239a45dc29505161bea45cc5e114b6176a45bc4fd0bce171245ac9c50866193a459c5e50aae1772457c9c70382125423e48ad8aba1222454c6390ac2262437941eb8e8a21da0f2c1eb03ca1ed2452c9bf0bca152c278489f8e7e213439b48939126) (ReplayFast.packedGroup 6 0x16fa5a8c2cd135e2744222832e969f11140634b4d854e0c325a5c039061d2d263018323011607ea4fdc90514610b561ce89fb073d0b0616082d514892d1e28a835307092a8e1eb8a05154614725a2c9bf01120f0406f4a8d84e2094c05b824685870b0c16e8a44934b0f044d244c787ae2db44de84c6897b0f5c25e8a8c960f30cc6228b0696870afc1638a448c2712ac3094b41912a039c3db4b3f9476344259ec72f18cd16ee25583530b752cee04d83948a5f18e44aa89c3138a0b342978b3496731aac2064b3789b2087c4d74b359662271225ec9bd09792cce4e283e71169267e3e3899e966310e43d74b2f84c21c8456a4a8191f22a0447d4b2d827204dc46f48a98eca22a2595c24d038208f24d2c2a713492ca62e284f115520104130815e868b34641a28d1a964f119c62d8c6e964b0d4418d4a33872a28cc1cb4b238272057a590c8970a9e218a233c8ef08cd104e4778412896b23bc25a47ef91de1fba208c8ef08212c7e191851505460e02311c6230dd11dfe24b877e891b025c1cc43d5891a0f5258ec7650c7215544d3464b8f8e192a032c06500ce0e52202c0570a261012036c39f00da0e5258dc885151e2222314c4510c512c6668989a88a3f271c41d851e962f04dc1268923010a07ca58ac9c7133a211c3cf4b13807a2772588c57b0e821cda04cc1c906be026438b4b0f8ee63522497cc5f0b3e1c244974527847e18942934b0d893e07ca585c49712ca07ca2c2c5130b0929764e28439083d0a461488a5d12592c263ad8aa5063e18cc37e4b078ba2316a582c9c50872107a581c48f07a92a464798a9111e928364b18a0c9603294c363859a95ff00141984879933a1ad443c44ef80de13ba57ec08701c929fe4e284390c9d194e0a5814f0ca618643198af68d1b26745164219933a29fa109c2190426274230fc61f0e061a34328477b87921dea57dc6370c212be61ab879e949726fc56e8a4b105d23be63e826118f502e647780b9142e2fe205cc0b91821285e6018c0517e2285c5f7485d9a5e0d5c69645858b0a217257bc8111231237646e8a9111bd17ce2f985f9066111ae297862683df07bc142831e836f125c23587a4828b06dc1f9814495eb114c22488fa95e718ec3198a54855b15844b64299938e23044f140d9855a0a6203bc08901b201dc1c04a5f94be0ffa53dc8e114f62392244c54709112bc6191860301162bbe037807300d202c2576cbdd099e3034607893b17de118a312c625047d298e0738a628f47261c3d14aeb849a248c11e4ae99316129c4794ae786a6031c1ce41a5826206940b24855836a2152572c57b0e6d2b8e12786ab04792b8604681f295bb2b744df4adf93821d941ed4add8a9a17942e249f583f227d40fd4a239076288a0cfc08b064506660cc819f0a292b6e42388ab11012b66628822518a50e0e1c089f507052b5e24e83d495ab08f450182429447258c4f147ed938e124c54e47e58fda1f946288c531892288c61e447b8d4e11ea55fc3570f252ac61278a778382091a4f1c9c7096e29dc3bf4843933a08f2404cb6d07ae05da403c8ed0bee209c478884289a7134c40444c189a6201a233c4670981117e22f8c1091df02e4609480993c62022265c9e31b5d132626488ef0996340253cc4c919f928ee2648cfa8a5f114c4e243258a5e28ea0c1c9c311f623dc49582bb064902960c180a48f2b055c55847838f2a1e0a529ca7914a51ade0a886b690331e6418d878b1031163e41885490b1d29264508abe902b127c40a49b1892e29224cfc657133d1bb60ab86ec92ef02d44bb44f989ea26fc27c89b0936b26d44e2494d929a271a4ecc9d9138d112e32a844a8d671acc2a4858c92a3271c4b188c112a10ffe00683fe856b0b5c15a42b785a20fc415b44f38a2613ca414c85110512b4e1f4835105421b4a0a1c3f3028525c605e89709273125c49c8480899f172c2674ad1912e15f44434aab8d5a2aaa567c5f70bf61d2c2784689859a1b741ea8688959b2614262412382462742565c3f107e60c6a564c6b5096d2b1e3ad8ac590b21cda561c9c70d4e11f255fc54f157d2b064b189c6957f1e3c4ba8862957b162455dc75b0d7e07aa55cc9c7106a26044a64ab78862107a15ac3f1056913466b784d0956b01443d84ab388820f52558c8270c462382557c9050f3623da4b9c95506611a264d7830c83d325cc3d641a383d2068c3444aad838227fe12781f681c303844ff80d89557152454349e7849a07da3edc0bf01820c6a1a6c7db100d0d261a4834d13a1147626385d30c8624ec5f7405780ae14744e0460d912e221a034c06900d607da277c9bf010e13ba03acd5f13ce35b4306407380e601fc0fb406f80de01d40fb4aa9937e13c452585c492971a444a54aa78eba1cda552c6bd0d760c7a551c021003e04544de89be869b34641a68d1a8f0720ac3c187808693346c1a48d1895432874324c7c70c912a7e02a89c0953b271c23e8a370905295652a89c08b17059c4f58164821f043c2c58b4302ee2db44de80b716ae12f2087c9bf16b216645a1810e81bf037c4df4a9b823e0c8a54cc1f300e207e254bcc3d0e12311462d4a8d937e2d640874a1b8b16286a301c2150c052a2e24a848690932114424831e950f21242af8488950b0034169803314c92a0e019830494ff1654514459f98c2)))) (q (q (ReplayFast.packedGroup 6 0x27a42094b5396a626fa5fec08b0161228e3a4873d0bed07a645181e8934f26243ad89a687731d6c354873686e30efc24a83710772084c0fa4b5396a60c225fdcc5b0f812f3e27688270a9a218a52dcbcf0c0512ee276882709760cc23aac15d14b5119e3aa84669487290c4df46318ac226244ab85dd12da209c54088fd0c621e6c3744bf78d9a1254578449189222a725fac24d0382090a5c6c78f119e2e322a1c6350a8520163fe8d51069a35842688db51b4e19f44024bf38c861dba567cacf137d219e289866c90cb219c4328a9089771e6c3c684ba93cb26242b08765134f18e44d3416382ca27940b1440188022e52576caed17292a6e3848c5a873f2a6c1cf494389b20c3a2bbc6e90aee171221fc943087d202640484bd12422d5a5f6c50d0bc128e651c8a488f77190c3dd8c049723225c2a789750f0e218c1a98bec92e703045c8488b911625ca3b3cb930ecd1eee5ee87ba97db28e41cf4beb800a17ca485cb57137e2f745b689bd07ad17fe37683308997132c6dc451d96ae2f742ff8643000a1472163ccef138634143bb82c68e97242c2f545e9937e153c2f4874b16e92f365ee89c117e224ec5e64be98d5610325f3cbb10ba2316a586c03d16191fb63f689c697cb2fc40bf8bee8f77190c1eb87bb18052f8e63984b497c30eb41cb4bdf8f1a218a5edca0109b12a6e036806115352f666068b9497af24c420545ff96ae26fc5ee864307ae247c2ff4bd5866604f2245c48b090d2f4e28a839e88ff125423f4bd18b62301259dc35f16751ab62a486ac973334845cc4307807a0c1a2a8c5510a7910a62148826979f0d041094bcd88c6190a5e5c1c503920c6a035c06b00fe293a5e4c827069d2e7e09881668cf301b433c46ad8d5a26824f0c0b713c10ef61de830a85930ccc1644a0b8d7a2e7a0fac1f5141607da5e3c64318652f1632187a8978714541cd4bc19762316c32183b114091d9e3fd84a88c0f1d9c3034bbf99f234325decd21087f2e6469e4301887e0c040af4bbb8a1a1a025dcc9c3055e0ccc1964bb797362ed6002840a9767300c6028a0506e61a623fbcd49189224bc63984b51476311462d87f71a2231bc6928467172633dc3fd8d0d09512ec66198a9693e709344f94b7f806a057a1d9c3b313812a5e61e8a97188a2dfa388cd4d00e90e6e1cf839b055e1c425d7cc6f08cd2eb63218c33188901f603e87b2900700ec19c83088f972d5c4df8b6d137a1efa221cd5110061f2c1a684d11016295c6dc8dc70c0a110a5d5c4a109161202581c25f160527ae4a18b9886170c344f5830a8ed31da420948db852625ca402c80b14ae236c4024ba985760e523afc75f06352e9e019802c8f9300cc3d8475984c60f2458146b38aba1aca163c7590f9108ee16382bf11f1031611d80c504792e9627d85e70b812e8e31c8af497431b0c21ec6330c210a2621e89c1066214341444b2184d6092412144898d7a122216ec9750f1a0b745904211842209ec37a4121808204821d7cbef075e2702506c1c30d7e093411e49439a0a270c6778777128512262af8488875f12fc1d7492d8ec212c216ec2dd11cd24a60da89b8906b07140934751906a28321d9c92d0ea2255449486f2875f190c02283d6839b35646ad83b3075e07325cfc5470b8d2d863c68b608d331a6434f8330828b04ac0a24b9d84c21d145c44b9b98a22dc46294a5b8dd21bb42868a5b0bc1049e0958126971b13b44314b758b8201045268b8d09e1140655485c50a02057a125c24b04d2090a27ac58709ea16fa5b7c6ad0b8d1b860e883308dbf1b8436f88f295a30774340475f89be1b4a067c0cf1131048e3af860682430c141848121024526de44b8831136d2a8e22689ae936f15f4455888890bb20c44558ad08a3b2dbc55143d796de0f5c28e44a990ba2dd425448ef96de0f5c4db480596ea20123e4c85d0f910ff65b783d711de0ff23aac3d716de1d523fdc85d0ff5183e42e860e89670f5c25947bf87ae2dbc3df475387ae2dbc3a944bf87ae12fa3b4c3d716de1da24f4c3d716de27a22e9c3d716de174a0bbc3d702ed190e5b786428e3b2dbc1eb871c8fc72dbc3f1400b96de002c6138c3a878f2dd41e3460796ea181a5ccc85d1a652e5e5b78c24972b2dbc6114b9390ba34d25a9cb9316a60c325c9c8a10a0216fa5c7c54f0e821e5c0eb85be8f2f1d043cb8b8f0b8128864e38485144211f25a9c3c316a5233e317890715011c0e38188ce972300d40164b8f80822e361e18304825b04b4093444396ea1e242214b8b8ba230f25c4c1310b1602bc0fc4b87892e02341bc4b8585060a1c46f43f193860fc44e2844908392dfe62e8c290f512c2e0468b0a87e30fc44e247c18f82119a564c9c712ca2b225bec3d311560e5a586c43f02bd04be0978b0c96f70d5c41d838096f313145498af888070f3c2014b77815e07ea1f8c3f307e21aaa5bace0d1316383a304cc4b0b3d066630489c2832f065c0cc80c696e721643b08736949b13c452684ea96e308a411283228fdb07043f64b6f9832070c60d4b6b918e193a5b4c03b067206aa5b3c03b0cfd2d9652b8db896c702bc28a4a8387822a0a5b0c90511cd2d2e1e08b4a8f871f0c209407981360d5403c4b5f935e031c1e583b907b92d7613887db04752d6e18d86ab09be1b925aac587113a1f1c4424b538082) (q (ReplayFast.packedGroup 6 0x18e43ad8db51ad2220c2548d0d19ee2ebc59e873308b307441d9445788a227044df889708a618e44328672884b1e8442c4309938a297416689c282fb27140be830907ee0fe4232430994fe270a0bec9c51386114453f88c713820b340be89bf019e10e444b83091112220c21282eb132624fc2f488a70bee18e457a44259bf627140be8bdd16ae12f426789c308a22fbc2318b7513da02e461b8a7f08c2319c677800b0fca12e42248b331b4e27046e78d690b7619f46da8c67187a279438482bc861718e44aa43098b322caa0bec9c508722cac0be803d10261aac05d84e907ee29720becb2b19de319c5ee89ed017230a461a8b0117f22fd45018b6d02ee118c5ba8c311896167c5f18a3b00161f9425c876b137e242c2c08baf19ee344c58c87f50ff615fc12681c1138a033c6e7845313863414166844908a21ddc53f8b331a1a36d44e088c71b4e19f46b489b7112e3524441888909520f4c6fd846d08e211dc4a383090ade27242b18ba90dbd033e22b80cf118e0c2c4ba868d138a0c2c22b88c707ee28fc1fc80cf08f205f451f88c71386302c3b58bf4878f0f1c261417d88a605f44e08451138505f65f489bf112e153c4ba89e5119e2d742be88ab09121dac5fa40cf88b2271416d89bf0872109401e84a308ae0fe41fb89c306260c54188845d138a270c2288457147e0c2c06789c10a12165422989c10c7205f432f8aaa88bb12ac59d8a6488b3271416d8a13019e162444b830b148601040bc82db138a10e45c7845909ae1f542a7845707ce231c4ba89c30e9a11443c389c110c61e54276845c8a7b25d44838827179e236413d85788947271425189c108a2270a251c0cf138a0b6c25189c508ae28fc18588c705b614f42c486390eb614243548453134e262455585591386222c32f845103a114f6509845c8947284c4df445d912e162418587410a9e271422b8a3f0eb6231c16d843914862e3c5a9804102f2116426b87d513861d3422e83130622262c5c840cf938a128c6fd89c508ae0fdc1fc8465137e033c0e784ab062d128e4e0845113851226459875509da2f7c198446583822fa2067c0cf02fe2fd2067c9c505b611940678b2a88cb35a44e28cef1b9e0c2c22b8a3f07ce369c4f28bef17ba27b45fc8c67187a02e400587090fce12e433e8db516ae12f42318b75186e0af4230c3f907ee30cc48587db16550af64e18d050eee1fda0bec9c10eb618e44c483db057a05f42cd8aaa88af0b6c52e430b94823024463845706150c2621c880317120e6c039832309b20abc1848b3b006a1a9a22bc9630d190dc65028bd8861727144e18a41180e302418588c708a227043ad845d13160d1e0e0831786a616b2185c9c51386114c5208c0718121114228844d062d09660dd8439100611342228371068e0c2c1828b0304b22a8c01a84a313450d1e0dd8bf706660dc409e4317918e270431c8a811202240c4c482bd155e277c3ad88cf13860b6c21c8c0d0cbe197442c874d0b360d84244855f17d61f4c3e8853d0d4e26fc37f846108ca0cc4018842504ba2f941a3871b08ae1dd419d8317063214d2606c9c10c7226244ef875b03a216ec1d94c0b93061172604c9c505b610e420f4c0785b626d2520c2db138a373c2298b2b038209344da8a5d15aa2fd446383f707f20f9c3b586ab1b4e26fc4858d6914822cac2bf8bf50ed609340e08ad50d2d29062668d4919de2f744f680b9185230d45808bf9049a070456a8b6d02ee118c5ba8c311896167c2c084b51476002c3f28c6709722ebc67b8d130fea2c643fd8dfb13862902266c983138611762298451138218e447982bd12aa117426687d30e9a05f40c983da9803233c4558a810eaa22cc4134a418cfa36d43bb84a91a1a341234bc8ab0c611a5634a869713a511f6520847c974b1ea43e183b117492ffe0bb846297cf34445ebcd2517292f065f38bc118b6190c0028bd697cb123c1e48ab297a3125404681f697571aa45884b0197ca2fd23a8c5630752293a35bc75116021f143d086b6974f23043464aab93122aac15e831e966f01ac2d84a5b85762a42221cb97088516066148c310ede2f9a209cd531ac106a660181a918090ef661487530f862e2c2094347868e0ef4109434784260d1c52d421d966e08744d744898b0212225d2cbdd0f86104c33d8b9397a2300a58bcc030d32301203bc077137d2a1600a800d162d297e009801514bd194e0a986c30ca51e0e0a681510f051fbe008800f150913263f784c88823104426447f38fde1fca25cc4110fe50f1e1e384b88ff72e4c3fd4b979726350a5cacb931a81117e22f8b96817302e45cb44b598ea12d25bacc0f1729140628089be96a32d444e145778aee26fa5adcb75137d072e0e58b5a88f711ec4e346c984c21b225bccbab138d11fe23f89c696df2e944df44f589ea26fa546c1cf15192cbe5bc89c68b7716ec4e346138c26271a511cb311389161632f858490f3165443c479582d61e523e7ca23138d1ade0a686b68e9b0b6c3e741e98e9a07a2356c83d0d592c1e2a28b6e816b02d45d34a4d83862cba059ca4d137d026605980988c6f1aec46286371065117615d845c83df2c1c5d8418f831e07ba5f5c6bd0abe1d6c2b44b838a1a176a5c0c1c9010207ca4f4cb8317022fac08a4091937e17ec413854d149901f6048807c8827) (ReplayFast.packedGroup 6 0x97444a878f0f8e1f1432583a504ad001e33988831336265422c8995133612541f383f907ee231c4e0875b0c7209743c7896b0986229c23a87830f02001c39982e488eb2a941d24459914e11643c0836114f623ec1ec898b0062268a22cc4c313821d6c31c825d0f1e2a9412b4361900e17dc286869b0d01095e1b085550aa21164584825710c50d86280803106360d8423a8509063d0e96463897510c211d44d086a7063e0e94251450184ba27041ec816114f6138434c8bbb104d001e4e0875b0c72055440388fb1316001c018831b09be072449c400793821d6c31c825d07b2058426b85ef0e1a1a7400387230d0d135e2fb89d3121e238a261c9c10eb6197c28983da897709743ee8b2d1455128e42c891888eb0d845c08859063e04e4308445792ee026418d441b938a270c21c864e8753266c45887a285bb05f402089c5165602f405d89c313821d9435381c10c721e3c5178b330c9e10ec1d489631182260c0468537092a0b7435786cf0df50ea6353849515390bae4e2844913850b860aa89571162229c403425992c62e9a0bec17d137e010412c8a1d133a16ec17042e5938218e40e886870d2a0cc2170c9c505ca106420d88c7008222540be89bf0b12096450e82e1133a26544cd89c305d6262c1844091937e228c04842eb938218e43ad89bf08a62bd44aa82eb120e17ec2a6833109fa074439185c085d7270431c875b137e114c57a85fb0b8a2d6c27e871f0e460eca172c04102fa26fc12c8a1d133a0d4c45742e1938a11244e14259937e05f44e080410f8e1f1412c850914160c7a12cc9c50082270c22487c50f8e26fc0be8589138222543c7845304b2271422b82db05c1096617588c707ce106412c8419118e26fc4e1844908a6258c4b5896f05ca125c46389c10ec21f143e38589011e15342a38859063e18d428c8c010d0e143446d898b118e270c325824d15f604e40f981f102ca11d459b42e58b76128a12cc25910c622dc24a8b8d06a60ea417284ab0b6a293c529899d0b56158c45888a713221a0c15d831f09762dca175c9bf09120baa25dc635114623e2172c895137e162445b878f10c627043b087c50f8e192c31c8a0b08b2216441383b311ce0b9448984a284b327043b087c50f8e023c2a6854710b20c7c31a85190d0e14344138a7b027209340d2816500b616c428a849504b2025c10b89f70161128e44a89bf0b1222dc4e087610f8a1f1c32586391416216418f824d07661a1c57d8987027214040b286a10bd5122624a848885d71f1c1758a0b105512261a9857285d71f144e08639141621641a982ea88c309340f94259938218d424a89c304b2192c3ad8afb049a0744343835302720ecc0f8816513162cda22cc281045e1544584445793861d0c4b986a686df2e5440243118ac60e72175c9c10c96115c3ad83e303a2262c1d942e18872107a16ec24d0382107c0f9843b165909663e289c117d6192c3ad86391312216422c417d938a05f451789c282fb27144df8a5d136a0f9c1fc83f7118e10e46e789c1008222543c78453138605f44ba8a491472153c3ca8259137e153c4ba88950f1e1f143ee87df05ba237c30d857684b315f445b89b70f6e222417583d3114e0d4c17084ab039e0b54527831101360c6c01a830f06de184c4c9893f159e291a0becbdd13da02e40058bef17f22d5c25e846316ea30dc3f28c6708c2312c2cf8be3082234144e187770ff20f9c6d383f907ee35a44df889518522cac5fa85990fb61dac5b6890b137a16045d78a791a2234943fd825917ba27b405c800b17de2fe45ab84bd08c62dd461b87e518ce1184625859f17c610443bb87f907f20fdc59587db121616045d78a791a2234943fd8bf50ed616640e0824d07ce369c46389bf138222543c787c70f8a1f743eb87df15ba05f46a484890382231c1008495049a279c0fc808f027222dc5e4448995ba2f744f68bef17f22d5c25e846316ea242c2c08baf137e26f45b68c290cfa36d446389c1187a18e45d28cf91a1a12a46fd896308da154c4c18b2d03e615ac53a808f0b9a1bb212cca1b111226dc1e98259095607044e08639041a122423b898314b60e52244c4ab062d119618f882b0c36237a22ecb2b14062fd2189c49712c62a72170c2e11316260c184c1c1062d0b8658e82c3066109666a4867d1b6a2fbc4e08c3d0c722e9467c8d0d095237ec23884771306251c54886f3057624720bec8ab119e1bb425d4041938a01040be41a187ea094c123417d859a270a020c9c514260102090ca010645033e4e087610a6618e40e889830aaa236a020c9c5061226fc0be8589112e0964521804108721dd422988c7147e1d0420d8797171e1aa44e18451138218e422e84570a12153c5a983130622033c339888305c2266c4ca8acf15ea262c5c881210696282c18f412186260c44226841b07f210e435384df039212045bc839f091e0684090445d8a7a2a0222bc9630d1909664df889702fa16240678259133a220a12cc9c5061219f40be80cf04b227144e18309147e05f4067845684b3270c5ee8b57097a133c2288bef08c62dd44df88970b12106c4e182591a9237ec68289c30eee33bc5ee89ed0172002c6148c350fca30c4625859f0fe61fe422889c107ce369c51f88c71b9e114c61e8347188a262c5e084b51476344469287fb1382))) (q (ReplayFast.packedGroup 6 0x2c52302c51513e116064c185550dfd090612781b50481119e25e85cb17f22f6423186430b0230a43a9846717161f022fdc439084d173656c89e883d70b342e640e38102038a0ccc76103d504460cc81110f5517ae3d0886a8bd31e344fd451d8eba1afc28e45db90fe17622e6c4511661096641d82588b87183c3fe45b58c92220a10ec33306720872109c603067a084a2d6c8170315167e4bb831a8b3709ac466421d844608722a0c08f0a81163e13d85e08af3209c4728b610b850c364d786dd0619147e4e386b5133a147a2bbc0d1020915ce25684028a53176c3428428852b180c14a832288cb271c4b184648a3b1d145724501938e1afc56640ad815a07c2111c22704460c8a1eec93b17b1043608683dc89fb373c30244ed83921c5a195c56109da1e6c4c4886a8237042c08d832a852b021c577428b85160a5437a438f894a27421c6c38f071a1eaa214c901120610a227ac1c503921e62254c4350eb10f962678bd907ca2dd2229c75d07d90ef605b83bc87c3012c19c832887b726fc2c48745105a2dbc41343bd84ea2ac21d2c4c5152a12da1a3cc5b09690b9e3898aff16e10b8647e8a6d11f10a1e51d8be6850b26fc27e85e70f690a0e039832284ff114c4e241ef9a4a1fea018c031138a11444e141b196ae26fc5b687cb137a063e3e18709077905ee4e383e1094e14a2087c24d0a0100c64e0892b00620d1c08786bb0986039a018c347038600c43b584b08063043c0bd8347138224ac31c83db03a2144c07389c31076271c59989c508ba2cac2cc8283050e20c4544883f10b6215c18488af170a23845748419104e00c441789bf05ce0b820bdc347038605ec3b584b082f70d1c13f810f17ba27b45f78bf9138a2a2441c818f1076271c14280e708ba2db40bb846316ea30f405c8c37189224bc00587e518ce2f8c264817b1bf620c46a48dcf038636d433e843913861ddc5b5864f16660fdc1fc8da717d226fc48589bd03de34145d787f914f234444d487fb1ad212a46868cf719f233bc0d88c2912ce26fc0e183a50a9e2b5427a89590d96209c41b43b3918215221a3c9c3138209fc495851d021e20ec4e086390eb620f441c885903a2271c53f88c70766262c1a3456b84ba28aa1d2c26104a60e9427a4551938218e40e885478de6151c37d453d816e254a28ec9c5021e14f44e08c6704fe24ac31c8db517ba27b45f78bf9187a02e40058b2b08ba2fd45b6876b115205dc6a4846316ea30dc62487e503662f8c264843910762a242cc89c31bf61ddc5b58dcf166629fc6d383f707f235a433e86ab137e14744de81ef1a0a2ebc3fc8a791a2234943fd84a91a1a33dc67c8cef036230a437c8967024a262c18445499306270431c856b139207442a3c221024914f6087883b138d140609b8164899b19ec237c3b117250d866888d0d06c10dc6136824686c32c643b342bd886604dc4ee427f84fe28fc4e2427f84fe043c253883b107e0f8a13fc10f1076271a0d9c92f036624c45ec427d938a13a452e41b398be2ed41b841b196ae2fbc4e08c3d16da242c5d2410f821e27040d889c5000e271c0d989c708a618e44c48ab91522070c36286c30f42283418f8599049a12c456a876b0ac2144c45585d68367267435f898512c613120d8c9c50892270a087c007138e043c35f89d8824b23ec4aa88bb0661043e08789c5137e11bc00381b1138a11bc2298007024906c644b89c71306270431c845312c6276414c88c11522070c5068993132e23ec2cc824d09622b543b582e1099a29d4444850d114e1a0434d85f6824b09341b0410f800e271c08786bf13b1043e4e282530a0210e401e8161024a28046b48b1319de319c2378dcf000e271c4c189c10c7236d46fc845317ba27b45f78bf9187a02e400589d90cfa23040e186af141a25541218ad51852043c09f80d704fa04dc61a846304fe369c3f28b75036612e461881b108160af2280c253138a001c237845306c322544e38983138218e44b189d90532230454881c30d8a1b0c5068993132e23ec12186490b321dac44488a706c1120e4918ae288eb102c3e1446f938a11244e1437198be24bc1d8837088cb20444f144598816000c5cd44158aaa1bf20d8c9c100061a7c0d843a58a9e26fa0e9c1d503a5082e38487c083ff12d4264415782ae1d52003c9c5000e11444e1417d86a622ba020c9c10ec2219a003c9c3138a01044e0817d000e082c0ff435991e21a02105c975112a1e3c0dd841512ea22543c7820b074a2cac5998599017a02ec4558a290d4e22244a3864f0f8e1f142c78464841706ec10583f707f22b8c28484588417125451083590376120c105850908b1082e0dd84b115c6082c41a4415895616ec244835307ee0fe45718509133a16544d68549082a1d4443144658876119222cc8950d6622ac324867283ff270c003817d138a116412c81fe88b316ec003441b94f234420ffc1bb04ba2cac25880bd01761a9c3af812b106a02340ff81fa874b22544ce86b685d7099c1ea42e587f21a9c26f8a6085bb1a9c3af403186a628bc129864f07ee0fe43558be9081211bc01887b1005e2804190831d17a5095e2b18a3283a7074c2744007938a0bac0be804105ba106c20c83e707f20fdc463825913821d6c31c88950f1e114c2ca8495000e12541f383f907ee231c4e0875b0c72) (q (ReplayFast.packedGroup 6 0x2a5a530ca61138902ce37480b294ef1afc3d2495d892e02341bd45d58baa274c4ae895a8503025c1404a6d859a2cd2534c9c51382270c22882cd1445298622882cd0ec5296e1668a2292db0efc56b460d8c1a09fc4e189c5059a288a306c9c5018228fc05f86a7138e2b2c11b860d12da270a306c983152117be41d860c8853255c41382e086330c642f784289493145415182c8879f0f3c4e84a43859a2712520c4a71515182e30589c6947f29fc4e14a3d904e10a45c1417d82fa271a40fc2b3103d28265b18b7a882f09fc4c18a908587267456d42c18f8e263a0b2c79b05860b0420b40ab815602bc0b240b38e8202ca47ac6cd0e1b10e43868bd50645212e423884b115d1b8613f845111ea27043cd88590dc125b631c8a9f12d902c60588a7f138521962b0875d10c9253e19887030ab21bfa432c9fb115609ec4324849893a2aca318c8cf138118a613f8a908a030c7c3248848816302c44e2850107ee0fe435589bf0b2e231c1f788ab138a1d74318827f13860b3459a4501938e267428089c68163271406080bf0d4e271c4ce850080e301cc04580710161188e04684951069152e4738a6911c5147e22889f8860b027c01486ab01ee0c121f5c76102ad0fa64ba8b610c460d3a0fec33306722bc2033c54b00ce0f9c4e241b7826e016a033c0670d7e271a07cc98b036d00a607c80290635043e09b8b0c80cf152c4e283e907d61aac4df849f07ce271c4ce8067033227044e286291385019e2a58a3d07ce231c11c82311412043c09b806700c6016c0fe81f3015e147c456c5150b39152e4a789c3059a2712059c54b0165124624889c6909f213c4564a39956e2712513c27f0c4d28861668b04943b0fbc21340f381e62b9a50dc439059a2da23efc0890fbd286645f843c942b23044704a0d859a270a314c2cd0c51063621c818d0ee9254641d8950941310e43c5813716fd280e4bc864911091a961e286a48c17129c30546918df6088437945a7924a169a272c9c10a1a1a44272486f9432270a435c55910de21aa4f7c9c50f32189a0c4c0bd00662ad20c3c9c1030e27bc0c449fb8ac222ac3ae85950bb927de35f8aa693cf26fc0838b4487330e8c1cc44278872109a4e5c43b0c9d21264248754936f0cc4381871303822f424d6c9c10ad215644c486390522074419888270f3623fa213c2cd084d26864c485509323248c45d831a930f02343ac47178e2e0dfa096c31b0f1604b24c2c9830f4925de09c8b0a928f070c4a3496d8c7618e452a4967816e10324a3c4790f3d24e604b8bfc88fb271c23e848081930324066837a8fdb271c1f387ec9257093453b47ad914225bc48987490f59249e4e283f30c4d24760a9814f02722bda48cc531138d223612e8926871f12841c74281803e00641ab8515149d08be140822f0de91f662be88ab0b911a361fc847907ee2ce441d8963118e1a32380c31f0a262232367c14b0e01117e22f8c03017227b45ee8a1518090c36166830c89771f6425d44f78c9213da105c20b08cd174e0a586ce896f174c25b490b8e822e723aac8c30ea906662bd81988ec72cc44e243e187c2270a175c3c505d50ea63b183a886130c244e34317862e271a477c75d1755139e32e84e68d670224359475186be075405d807a8e2b214c3a8469386ba1a4a173c71505cd239616c89768f071e0c1ee43e587ca2bb246dc08b0b39236600e801914092356011801f1409233601e881291930a8c1d183829177125c4b2808d143d0136197804d0f5522de41383310f362912445c9070dd12226218842290ff031c1c146858d0a271a433c96b12de274a432c96d06610e961d289c690c70b6c3c2483f811a0dec1bf89fd023a0a5230dc1390c3607e2380c6350d9e235447d46a5886e2b5a0cdcb59137e2db432188ef18063014352819b13d1164628985910e0120de35a89650f4904f6151813d023e0e0a40ac2a7102920d614f837a900b259c19840d98536036215ac29f0569200e21c81aa8fef022c3efc3a706fd1f5e0418a268fab16642c48600860f10e418347d3938e2674280c8470a022a4c4e547d19022271a223c963088d1f2e1ab883b070500e61e08039163d1ede2188b4c8f6b0b344e1461989b2087404581f48a23186428847b386a20a7c1c047a3892e12543d24797836a0934366478d802e004426f84ab07291e164e2843b083d1e0e5ec879115d91d9e1fb83f908f22fa23afc24f092a07045704759838212544fe47558f0a23223a8c6c513411d364df889d12cd1b1e4e386af1306142a273c6c709cd1c8e4df80390212037238ec3b114091c6e047808d09fd096e35a825a80930124192471780b21452386c4390032006c5b346fd811a287c2cf446182721182369c0990b3d01fe12e8ae080e301c403f459f8f32167a367c63509451b2e1518b468d270fdc369459d8b3a0df203fc07f0b3a1a4a1eec5cb13822fc45fc83dc8d6f30c4625892e89e326fc2a7889709e11a4e03f807106f9066e349819b138113de18f897909ed1ace1d38095020e02c2335c13904c200fc335815e896f12f42e58bf917b230cc38e8a9b08cd111e4e3899d107612da216c42d0f5d0cb622387ae84171d4c10540d381a2034c0af432793860c9c517832c8d3302143d94695938e1afc50446858d7e1e7a341c1c30d6a1032340c9c71302) (ReplayFast.packedGroup 6 0xf566d383d48a8b26f44778466858b27043b08907120a228c162882f104e143456844f5938e0d4c3df841990da30f2048c9bf0122228c142440f861221b427a43d59a7218541b7406580b6260c118823705260f5413f88c7133a103c1ea8545138a00a41e9847100b6260c4ce8231046e0a4c058848d07aa09fc31c8a91057601b403288c70b2e28bc20c83f907ee1a9c3558025004e26fc1928abb17b515164e084511389103e207869510a621444e2845113821b3c261874e87c30b341f044418e7a1d244e9440f852626121eac9c5059a10e43d7428f80ce1e3c4738b610052165c35589bf051e229c45888a2851f26fc450878f105e0a14147833080b7271402d8a430892189a02dc0b1057200a41e9840f00ca016c4e2425b9182096a12ac25508820f522a1c35b103514a61a9831b07ea1f5a288c7f51a0a3442287c89d0b1226743238583158913d64c5854685370a6c0f044d7938a11444f7447387a20274159878c88c312f4231443d89ea1902217c9c50872108a04ac107012a0412029c56100a5039e073800683c3008c00e8604832b065434541db83b607840af439997f22f62085c10b073110a606389f0884f12f42be8b5887e702340fb8bd10efd0fc6460868087db1d6c43b43a585a62a0a1b6c98b06ae11cc597427b804600745244221844209ec2e442c5937e1ba42fa42a584d209cc4e8429383861afc1214179878205e20d5c27f144506066248c5e818318b430f40778eca0fb202dc9c307e62b2c3cc8027085d00a64e284d70052271c02d83f907ee1f6c35588f7005201dc4c5830880ef00a44e3805b07f20fdc3ed83ef09ae18e446386ab137e165c3b086ed104e23ec13f8a0b1385016e0be80298d7e00a40c082b10b2e267402d89bf00ce135c05b807707821d8432a84550e8e14442d388c1047208c4429883b0a62144c3f08529018223041548b8711d6260c3d240c19462030424b867107e20b6c38041818b2e267402d89bf0052135c05b807707821d8432a84550e8e27142d388c1017602f44408887030223c44768a3d0f3e1a4435384888303267422a873b0e8e019c4608239046206044e2899d141a230405d80bd1222218c2ea86a7111e0e9424b83f0830303041548a2d02f3258c5c340c191c625dc47340779386271402d89bf017602f44ce8231078228ac183803d08720b3453f80a90d4e027c4a886ab01fa03dc533807709b1016e4e284d70052019c11c82370b2e08c406081810ec21bb44ce86bf1576255c21c836d054a1afc1b6899d157610e43b0895703021bb4158885316e621643a086cd00b621ec213813902f2216435f87610c5a2bdc2c889b51446107c4e186f104fe231c530829282f30cc400282bf058a05e401d86f700c206ac5aa8a03102210f20bccaf1092e285202dc99d157617bc42986bf05622dcc3a086cd06ae10e444281790786016c4648b48854b220444382a5089e10a45b987410ace16bc21386ef0bbe04e428984a2889f231c20f44278d9a216421c87610b16016c5a48021000a16c41988a23089e270a1b6c2cd138506063b086ed0d7e255c21c8125141905e609c899d0d7e0ac4429885916e606042db85a9110a177c0bc89c300ae14c4579891c83031c04465843c824b26d4511841f04fe231c4c18639024903e61e583a105a9030605f80c10b2e267426b8029057602c411c82310d7e1d6c55d89c307a223045128983146603e40c084271182267435f80b100520aec2cb89c307a2135c5128a3301f2260c3ad823904622d5444e8793157e14c4442864710a60e741b3865d0ba6150c16d83a30fb6118430d836d040e1a4c4e4850b16e2143c3674181943612341ce851512162e2439b825b05620602287c27f0099109e4e180bf01822b2c2134181933a216432f865d03021d3c16d86a714b9135e4e18a61138112361ab8353165d10a62e3855b0b41105e426851c87e3019c11c8231011a0de4154829f14621aac5858139013e1e1447143058d4e1222109c353092a16720c5c0bb0d5613a414f889882c714542468b1e819f151438a40cd8096062a014c9c5087210a44e280bd147e02ec35389c707e229a44638239046203340b183050caa0f04014809f09ae1ebc13f89c308a2111422680cf011a25b40fd8bd50426143a014c429138a02f451f80bb0d4e271c53483f100521ebc31c84168a1f283c30144d7859a270a182c0bb119a1aac01480f71425058e05e80bb0d4e271c43c8b13078200f418240cd8852271405e8a3f01761a9c4e3899d14d2169c3b088c700ce165c414879310a6216430680cd0a121ad4501831f08aa143c448889b058219ac39c87eb09ad03364e28429017a28fc05d86a7138e165c4ce8793011a29a4414885310b208e41188813006e033401f82c10ada14c41b38635123a1aac0b181fb01ee2822409c8590ec227141ec881309ce00a418f87af0a26270c13f84510c7219b2306c99f0ada14442984429937e18342cb8a3f118e29a44e2842907de1d8437688f7104e29aa3d6c9950f5929ae31c88f904fe270c4e282cd1669282e53689c491ef26fc3b0859712ad10a62cb8a3f0c1a29a44df87610dda231c5058429138e260c5348a6b1416165c51f860d137e1d8437688c711ee255c41342f385e60e0a505c9c513860b344da483d907a282a544cc330b76))))) (q (q (q (ReplayFast.packedGroup 6 0x10042068953101223940e1827117de2fe45ec8931014200845c985550add02865028373024a271416b8922810f021c4e2409d86ae0e8c16a4087814210040f283e502ee2db406a89c7097a2d5c4f68087138611440bb8b6d00aa0f444e384bd16ae16e42d285bd04c202dc13a809d0e4a03443d582db0c3a160c4c78851063e1d0c082409d82ee2db44e183d1097a2d5c05b805508a2049c4728261124614aa043cbef17f22f640b388d511b205dc5b689c7010e00845c989c3055e0f4435f81e9013a1454519836d05a907a62aa8532810f05dc5b684bd16ae235450284e3010e02dc1e086c882cf02dc0b3817716da12f45ab89c307a200841578b9303d205dc5b684bd13c22d5a0f4c5550ade02dc4e181c31366040c199832682cf28144a984bd16ae05dc5b6876b04e218e44c1816702ee29345b641678df608a4359410586ce1e62068c17716da0f4402a8095097a2d5c1578817144a04140688b9f09c5049e4e182b3024d02861f2817716da270c1e880d5138e12f45ab89ed04c21d1405b80a10f222f645fc8bef04ea01544e289e108a214ac0e181bd037e1e643d582b30ade29942b1857681430f940bb8b6d097a2d5c05b89c307a2270413a8055012a27141f2817716da270c4e08055097a2d5c3a280b704c22954437852b014206fc3cc4095897a2d5c0bb809516d904964e28439097a2d5c0bb8b6d04c2267405b853d149a18943b5812481ab07941f289ed0156100406a8bef17f22f640b389c282db1d9442f416782ce0b344e2416782ee2db41e88c05180606bc0d488d511b227140f4844d02ce0d741fb847305661a4c3b28639149a107c0b6843713ad07a60f489c507ee189a0f4c17716da271425e8b570c4e0fe4369416d873a1ee42b1898b0de5059e25e8b57138a05dc5b688e502ce1d0405b83f50819059e4e288e501322f2c24a86fc81ab27140bb8b6d01aa270c1e8805505661144093c2d70f5503564e184bd16ae05dc5b6864d0e8202644e2826111ca1b4c5e586a70256049c0b6816701aa1254132401d803a1b2a0f2c23903d20f9411883e5097a2d5c0bb81e516d908e605584008463211c4e384bd16ae05dc5b68721151a22a20f4c3e50156100425e8b570b7a1694455888702ee2db40f285ab0e3e16ec45441e58a7a09c452688a881570f9425e8b5702ee2db44f68745016e14e4048c9c117de1e441cc40678d6e2f8a032c131015607e2023c01900422bc2012c02502f900ae015804702c1018e28a88db0645016e1d787a8805329fc012c065138e00a4012827f138a0b345114029937e02f405d86a713890096530806513821d84463805b004a1cbc39985bb0612262c2a8402594c22fbc22f800b00ca271c4e283f707f21aac5ab84bd0b961f6c5b689bd09661e0c61b87e5075e30cc30480291a0a229c4588d691b9e27046fd88c700b6019c0588d49047208c42cb8a89096a13241b0802500c607a444e82850e82165c118823900ce016c4638a6100ca271c4e283f707f21aac3ed8b6d005222c445380b113822d5c4de83af097a172c259878315120d84012806317de117c0058c370fca30cc30484b5099234146b48dcf1a9222940488741114a209c3a681e519de346c51d87f91a22159a048c54b01222c5c15f82e0812302445ee865511dd0a1661485bb061230f44c586390f520c2c47d87c111460a1420541e99a7233bc3bb8a3b0ff234443078d2507a9024627a87090f81018e44b80630e8207a42a784f1159e0fa2031c89713821d84031865509ca20b41ed8579069e125c09c866f0a8207ca031c897137a2d5c5f789c117ba119c31c8c03180a0b1447d869d0efa25ec43389d30882276a012ca6117de117c0058065138e27141fb83f90d562d5c25e85cb0fb62db44de84b30f0630dc3f283af186618242cb82390162019c02d8a89096a13240148d05114e22c46b48dcf1bf6231c33e8db51b4e35241188a790a2234444d487fb08860f544f58897051e1eb424b897501220d3c09c81f3011e018c27f86a7004a10e40af4361938a10ec5308bef08be01944e383f707f21aac5ab84bd0b961f6c5b689bd09661e0c61b83af186618242cb89c1151212d40148d05114e22c44638777059a1ebc1b0836f1a4a344451d8cef122e22743f8890f12262f7428c8c03180a1a742fb89d312f62e8a28cc54508ce13d439287c10a3216fa1b7c065138e27141fb83f90fb634143bb8a6117de117c00586ab16ae12f42e58b6d137a12cc3c18c370fca0ebc6198609151212d426487f90ff601944e389c507ee0fe403380b11a92016c6fd8dcf1ad20f5444b8a610d5600a445388b11382231c2cb863906120b141b745679bf634e430783d51a4a346419d8d1a8a331b44629436f931623ea1b0ca6117de117c0058065138e27141fb83f90d562d5c25e85cb0fb62db44de84b30f0630dc3f283af1866182454484b5099229e42888777005201944e389c507ee0fe43ed8d0514c22fbc22f86ab16ae12f42e58b6d137a12cc3c18c37075e30cc30485970162019c02d89c1151212d453c8d111a4a0b3421d88a711621d846b48dcf1bf6231c33e8db51b4e0f4c6a4823106c233dc3fd8cef122e227448987dd0b0a0d4c28c85851ad2369c32e8b411a7218541b7451987aa024453186350a321a1c47c88fb00ae069415d898b0cf1) (ReplayFast.packedGroup 6 0xa0614789c484f7052c48e420b896e082a133c1530ba509564ce8abc820b04144e2409d908e0272120ca5b1389011e00f804684730fc44e341ff908e0a020f6c837138d078e4b1895c83b7098c3524189859e0622070c0e1137d04063b58563020217820eac239137d072e1df825483670abc13d41a18ab61af42c640cf918e251a012c1a1004a1cbc3998729019e271c0d989c5059a270a0d9c9b514ba288c463827f0366073c24a8612836715444c58308834329844e140259386068406780250c0106860d085890e82270c35483ed14c227020d0c0cf138e27142c489c3004a06845b6817715da2874166803d04a61bdc5ee84390eba21cc43a86970396073c255824701ae09cc106810505d60d4c0d941cb8eba1aa44f680b9186e122c4e3810714c207fc4e08bef176218e4231864306a624c420741b3818e293a0d0c0b514420fdc35381a107ea04041ff419b8f8a21143aa40cf819e270453089c28333230436340cf9386066c0678b6d02ee172c05c8473187a021c67781991386066c0678b6d02ee172c05c8473187a21e4633841117c60c74530809083332bb418e84c917c6319c4e288c112ca1d9401484bb03321802033c7e500cd0486503805f0242250a0cdc9c3138a2304166819b005229743b389650d8d066e4e282cd04a629745118445089a1894341887909ea094c515809f087200f423c84770d1a11b41fb824704ce09a41e0807908521f7c532802b024104261298624819f271408488790872033c46380b712a6040c3f78aeb05a2107a067c109033606cc49080910212066c0438cef019e172a0d9c2d518ce122c61b841117c60904083419b89e20422033c0670821033e357824f016e033c4cf83c9000208fc11e80f10206078c491803314de0ba4072410982122714129803d016e10e451581db03da26cc07883c101c9066635a87410a1d04264ce80b7010e33bc4e2810913ce16543ad86b506c202ac2988b070ee104260438cef1386094c05b89650eb610e401e8a0109b228ac09c82cd0d6a0f0418782a9054e048408487dd1182237a084c1090e461b6c28740cf897a033c5ac40a582ee0f7204bc1770b9502561e082a306f1021e4e181d5012a27b405c80970336270c0ea8029012a27b405c800b012e0c846148c350fca1fcc35b83e5097a109c5ac8087014a02e46148c35036502964e3899d0d7e072c048819904ea271416680a48397271c4ce89f70d7e100432f865d0a620afc46089e310420f04046874306f20a7c4c8419b96da05dc1f2848b186e1fcc35b8c29020e066c4e282cd14ba1a9c1fb83f90102072a0cdc9ed01722db40bb83e509161fcc61b86b718521aa427a89c7133a2db40bb83e513da02e461b848b0fe61d7435b8c290d521824619859517e22f34231873f033627dc32c865b0a622c1c3de889e89eb271c4ce859500522304564885110a618043a08b72820f30f438481808113041c04480e483670ef44e08bef17f206cc5468c3d189113c64ce84b98e7e1aa42ca83ec8643075419089c7133a260c46088368643270c04b8321059a2712190c9c514ba026435341d5812a27b405c8c670972122c23983e502ee27845b640959386025416689c4812b2f744e18097012a172c05c800b03aa0c8453089c2864327040488c370fca1fcc18e86b7187a30a443c80290641126e2b185ed0fb1124e05c848b801630dc3f24321938e27144d1820f15610c7661b8c49125d075604a85cb0172002c5ee8c67097211cc3f28c37012206d412989b882230d4440f409584a600f44e1817716da02dc4e28439012a270c04b81d5138e2714213817716da02dc25e8b5917ba04444ce8aba8223270413a80a4812b0c7422f8bef04ea015422883d1012a0ca408884d9102e16b40518168814b270c0bb8b6d138201541e88095014907564e2817716da02dc52e86a707ee07540d0810114bd0c7663384b9016e11cc1388516812f0b3c24584930916172c05c800b059e0d2c633818912e225cc4e08bef00ae2db43b08bf90b2a1e0c61b87e50fe61adc3048c29186624bc1708c49187a025c4e087610caa2cd431c827f0cd9025e5ee84630c861eec6018c0503522d640d789591726126c32e873309e2025c4e28a0b095212ac190831d089a2f82278c9c70a622304564449b8e821aa422a85ba892712e42e580b900161f9461b8aed03120242245c17716da013c3f789c488e730f400587e70fca1c246148c34888f1284245418f8ea6063a221c4390f5d110604684950867071450f442d811a287a205c1f1044a1bea1f4c9c709b622ba18cc3190bed0486151843902410f6e3968a5287ab1aa43ae86f8874f24ec4e04217842e0e9c49c43c9863e185c50c43af811a27f2133c3c904ce2aca1d6c3c110290dbe06a8bca86db0f0441a43618cba2c421acc7650c66126a1a7c24d0ded05ee4e3849302f50b86455807685ab02e422f85cb10122fba162c9bf011a0f0412789ce857f2304223428587de0a12147c78b11690a160e0823084cb23a41ac4261811a1ae211cc95f0b8908c61a98a4083d32714166864083cb34144e187770ff1059e219813703e6023c5944125835e0eb2082c445085903561e0862281a3042401b80e481571f1c2c240a1820e2bf2043c3e5097a2d5c0bb8b6d13da03544e389c3010e26744e280ab016e)) (q (ReplayFast.packedGroup 6 0xf3447d89930dda229c56745a7849a057a005c3d7001515c61ee800a87af16f41eb44eb899e0f5a23cc5e709d50f962c6857108f20f921a2c3450b4e2e6a340c98b13060c5a322cd490c2a270c3bb81ee8beb245420987730be9106620c8bac8bcb19144e045578bca155a304c609161e109a0cac1950cd919e62f38bec885f0b3421745f59a722ef22e5c6150c1104f609e8322877f1344269880b0ade0efc1e344cd954a17d21fec347099a0fb21dfcb6509fa145a022cc2900890cae1a98484831f117c26841718416063c67c83fc82bb05740b8832a84bf0efc12f88488b7b0afc2e58090899f118c04b84ce8b23371c2c843939b8e0e4a27ecdc709f9100667c84008adf373c2b745b79b9e16da213c4270b79183e30785bc83df07bc3fe4609884e1ffa16ac2d50c1119d65e38608874f2e6469f4045874e0112328c6a90ca118b60da862c8c3b112430e43a788860e9a30cc24d171107e610e8619026207e22fac5f5063d17ee1f785fa85930a8c16446718256082203bc51300ed110e2218090882b105430183308bf70b342fd466f8e860b3422489730cd72b2c217462b861e341222fcd490c2a24520d8c1b1063b2d5c4df8b6d137a0c72148c9890d2209fc22881d10522209c22f443d887a27122fac6330c550d264e383490f3d0f7e2fa89c6809b12bc22482b9009a2f0a1a4ca930989088e1ef88b4833f0d142d38349044612644fa81f50262067a32dc2d518890e56106820f07290f3631c898306160f345394199938e25940cc43cd8d5e0f32059c0b3100919464c486390eb6253a1e6c6390eca0f32326cc05126219d42a3415382a620e455044138c2a104a321c24d005221521d4c9250751174e5fd867b0ba518c638989328c5b0934058879c8c3f22ac459461d84fe1144318453f87ee0fe43ed853e8c371ba4486874b0dd1088e2d3822306910826100820913e913fe12484fe8c2f0144491461386a6018a04ec2af0139152635f89c10eb615222c3c14b0292161c3b8460d8f422912303c9c10eca18e4049850d0a8d18163a188188aaf155c2e4460393821a7c5dd4601836a09c425844ff84a226ba1acc6c306b1016e5ab805b137d13c65ab84f1137d13d6614809118622fbc4e08bdd08c213fa02dcb6d137a016a1f6c34709ea0fb22d0c61500e906c62d08bef03622702237c347076211ba2fac8c10d2911be1a383ed0cf62e4c5e241b1836211bc3e145d398522fbc4e08bfb08de082a2d0c67b0f85011627f85d30b42011416545f18cfa171a2eec3ef0461150e2a184e88bab093411e45d38ae213fe61e8c45164e133427f4091857e02422d2c8c112d21abc4c1857888b70ce45a5442b82460f1a204c3f707f21aac204432d938a10ac19642ad91560ab2195c8ab10620caa201c45b04ee100a295c0b70a550ede35581b8876b15542d242c985920ed41db89d08b9724ec1cc44439276110a2e2cda90b89171e52b880c8b8b295c6dd45bf9aa6358a2decd5110010d861b087e68b730d843f2400b80161f922dbcdf90ead16466fc8788824737e4091456f9bf61d5a28bcdfb02450b7e44082df110501c64ce89c680d301a4037807085b30f9c2b741b985b200ba04dc1b901350c8628b89c485970b54190411185960442187c59113850b5616a830e8b5f01ec18d444388862f622d6c60f0ffd160648d8422886f0f0458f43cd8e061602086c3cd02190bae21b82ea816726fc2bd816b016516a6629871318a10d1601180210689169e00c801b06890dbe0e284db06dd105638284148b172714166858a8b4b17c42ee45a197e615c2267cbf9099d02ce0b780b28b17162c4e24597938a270c22882cd0ec510a65cc84288b23106c2bb458d978e2fca2c5c4510ec50a1e3bb82868a670f4c02b8532890b271c25383ef090907b64e388c103d913563038dcf09a9161646288328b0700a463344bb918212ea2bcc83b12b515de3bb8bd68ae31744593456f918e1a021f8c08d11a104966018c0503520494502439d820e30a435b426799ee0fc202ac05700a9053e0a7814b1056099a1cbc397146e0e722b6c57d1451159e46188e0816702cc4df455b930615c22a2c3551649030e3ae82ac815b030c056407d817e06fc03e4191887206422a0c7771385024616a809117b9118e5f7846285871654161453d83120c6a0dbc24d036d14e612682468137026c1aa86988a670abc19345198afa227458d451787be112416688888a23270c19a83cb065d038e4df824f01c50c462f088b906210b5616a8bd916ea285c230450f892e259424044ff97e62c9c1f284f58ba211e2278cb6d137a12fa267c93b17b112f618380a9145512ee4b1883b145911fe4e384a7038211fa02ac0550cd901064e0865f008112de394872f0de512d64e384a708fd12ce014824689171c4c3284479987a2f12239c9c50872107a0bbc17717b22dd450b8bfe88c7025c5fc8b7501222f745ff43a7861e2f1c5ee8791074d019e3f1806688bf11243704443812e12ca214cd27172d109e69387fa881f29e4288440194f2344a1faca3b0a210fc651d8d1287db317425a43e598ba2eba1eec45f18690f5e22f8c368017117c00540b9817230d21e4c0b9186d0d8605c800a86430f5c3b7431d87ae1ea2187c3d718650b5625e84ce857f12f42e5417782ee133a147c4431389) (q (ReplayFast.packedGroup 6 0x124c005819918520b2c1a384c903ca271c460867d0afa35a430a89c10c72260c5f7843913861ddc6828d490daa34e42e1834d101616dc1e3812309fa2d9426889150c562f5c593820b167e319c46c8cef0d7e0f7c28a889d0c8e02ac24687a310a61c6442c853104f6057a062c137093e2b4c4f98a85025a080c4fa404f96ca171c02740b392ae28f2018c6151a9210a422f84d109a62ef4018407d9b6a0c846d34055868a1f0a016c4d1005a0f1a018cd4d00ea00c2027c4fd0b2210aa01dc741158d00264be80088063132c40785b7078e048c33e84fc805b11e4091400b9386002c4e282cd07ce2972005c1c1001500ae09c85a68017165c018868106a6125401589bf138218e4005807d04aa0c5c25289c307a227141668a9d118e2de401487431586013c016832505ea0bec177833509fe0dc4344400b96ae2fbc00583d7138218e404880310d0218541a98d39005619f46d38d49138a26fc5ee845d08c216244e18d050eee0b3458288c707de36d46b4803b0b7630f41ce805504fe2bd41858909120e06cc5d98459175a0d1c26481e50b860d34405856f078e145c27e8b6509a224541878bd717f62cfc5e28cef18522274059407d938218e43408353138a1d0c03289c3059a0f4403e83f707f21a9c3ed804f15aa173c062802d064a094413c82f505de0cdc43f407d93860f444e282cd0e860a141a98495090e111c08884a515aa11ac128824909fe23cc19282bb00ae013c5a880930636051c3b580f30a0900ee4e283ef059a117421c863908e2208c3d782bb0c5100c64e289c303d600ec4df8897005627144e08639092a0d4c34080310b1209643a2875b0caa16ec2428a9d01ce231c03e827f14e615341088aa880fb01f401540318d020d4c31c89c307a227141668743050a019403e827f088a113454882bb00620fdc1fc86a70fb62b5402780c504a20c9406389af09421ee2018c9c5050a18e4340807d04fe2a4415d89c3089a11141a9806507a20b342238ad50c9e094412484ff15ce00c4074832480fb27143a1817107ee01f20b8c7431386044403e40e7937e13ec0d185c080fb27144e182cd083a1ebc1fc86a70fb6013c3d882f70651015650589c28077270c53089c50056270c0e683f9007625cc26f403b82e200ac0e689c308ba270401d865f0cba039c4e2845d12e600a41bb82e480772714015845d02e207344e1827f13821d6c31c843907a20b3402a8687177200ec4b9824d0d4e069403e8322807700ec0d68774839b29fc4e141719416270a032c8c7118222ba020c9c513861144166835304260214353805106520bb41794031938a10d45af86dc805700ac53089c2805727140188d39092a0d4c0158065118e0fbc02089c500ca0fbc463802b08e227043b289bf130627144e182cd092a18e42be825f049a06ac505809311f60f3422680570a1a07e40b840418902262c4e285bb13821e445ab89bf137a2db42218bef09e20d4c20c8db513860b3415f83c90cea18546a48d69039a06ac4e08c67075218e44df857d11f62a44303857500822cf44ef8aa511260ac444141cd9a0a2d5c15f89bf137a2db422184930cfa369c5f184c903ca170c1df8915061e2c9c384804480cb29fc4e1402b80620d4c24a89c513860b3458288c707de00ac4e2824d1382270c1668b0507de097c0d58065089a282a015c5bb0902262c25289c1092a2714166825f08721d9431c89bf0afa09340d588fb15220c2c48481d5005501964e289c3059a231c21c84950eca18e44df857d130611c447d83cd121200ae03281f90366184c001802b02e3209c19283d312ad00c61a989c502e2182c4df80310afa270431c8765112e270c1668a4b035629fc04988c70a1a29cc4c5831682e326fc018857d112e27144e182cd149623044b185e90cc500c60b88259138a11dc26a88c707de270c16687771b6a30f45ab8b6d137e26f45ee865b08860afc1e4839d138218e45f784930cfa369c0d58a0b006234146b483090546262c57488fb0616075422c8bb318520d1c23387690992103c20d8bbf0c8a10a41324171938a11dc26a88c707de270c16687771b6a2f745ab89bf137a2db422182bf07920e7461e89c10c722fbc249867d1b4e35246338be31ad213240b88b57137e26f45b68443057e0f2423b839d0926319c5f184c9138a13546b4824d07de36d4463843917ba30f444b89c10c7215f433e8da71a92260c4b1846d0f6a1ebc0d580310012153c47d82a906ee30a44e184f51712240c480890703e606c43bb840f039a2cb42008d0503de2efc1a6842910160e4c17f87f10fd2244c3ba8add0a6a29d20b8c1ab141600c468281e506120a8c4c58ae911f60c2c0ea8459176630a427a8171083610a4213826489ab27143da8a5c88ef16ec4e287b509aa11dc23944d5937e27143da89c104b206ac25889830eca18e42be89c30bf62a4415d839507a61bb44ab8a748727352416383a71a9a16fc2688b6509fa0e4c1e384d51b8a168449a464384de12c432189c28cc727040d585a505121dac49645a592c6198c330866516de26ea23ccb6509f9099622f83be83bb26fc27d847883ab241c4e089bf0afa1d9458e86e906621bb428688b104ca077434d889303a90f363b2855b079a0aec376867904af0f4c12b454f937e153c44b87650afa18e44c185a50012) (ReplayFast.packedGroup 6 0x51c4c5893f0611051e45b800a826f1dac13889c8825304dc2fb40dd8b96104c06e4121977e1ddc2144107938a0fe436b40dd869a13444058b650ade13f428b83c6816b248c094402d805a2712012c9c50b2e270401280b5133a12e421c810704a612f401e8983138600a41e0859501ba1d041dc865f0a62096a083c0b5004a165c4e08521034a139a079c0f3138903760b082cd0242037205ac025138606644e2876714fd020e01f898e804b271401289c707de0d4c25383e2809300a44e283c104a600f453f8a0b010600f445582cd06961fbc02b83150e0e012440140838d4e020c1ff81d509b901262ae8500804b16ec2cb89c1036627144e182cd0eee271c3b080251ad22fbc61e89e507aa1c2435486391a920d4c30a81ad1b4e02d40d98597138206b431c83d5138a270c16687610caa13940248827066205f446381ab0bca08ec334854a816b2f74129803d039629fc0d58a2b0dee231c1fb83f90272180c05a88270a8e2db40fe898b08c613ac5ff8d39020e068c1a38d0503ca170c0b8845f17ae2cfc0e0814719dd06b64e389c507ce06b20fec6ad12ea271c2cb89c103661d6c35489c30c72142437c82cd166629fc0d588c709860c7c3c3879503fa19542f4828883fb10e401e82530b2e277437b813907f610520f6c9c10eb618e44c489c3059a29fc0d588c7152210944d041b3836627120eac49b01c9074e04183ff01d603920e6c35f0d6104961d581248367271c0d983f707f21aac59541b78cfa13f20d9ca7f138506c6274876c835b271c24881d3147102d605a8528834b04e458941a3938e0d4c5d68c03180a06a45c98309092a1fdc0d783bb071d03e615c80f8831f271c24a81c108f905c66da867d077d059e0e1872f0819057e170835912f1051e2878a7a826f229c51e412d8eca0ab2074cd490c2a1c42027c4d1069a013a073c9170ca6267c4bf40c1836a002c31680748167093425984b081271dac34b4049920e0302016c3e71471002e4e18a611386024c016800b138e27044e2899d0cde0b344c186bf0c720124049800b138e260c4ce81ec809323041ef87a310a6214442c80b30016271c460824d138a270c01683d1059a1e5c0da809d03fa012457840b383561522049c00b138a270c01682cd0126271c4608743130625cc0968601035601d40e18606812734144e1877718ce2d5c5f783d7012202cc61480670ff21adc5f1867d005a1d0c6b4800b138e25cc07384f5083619140498a8f00ea0a040e18da713b20d3469c8147005a270c4b989c5059a002c4da82811b6a03a2049c9c3005a02cc3a189c512e627040968db51a0a1ddc6338b5717de0f5c0488c2900ce1fe435b8be301ce13d420d8645049a10e433e8d690016271c4df80931a720c3c22f84d109a600c402789411b4e33bc1538ad3093e04dc0db86050afa18f44918619060214541b387cb0ee1051e187818e825b2714079c2cd089219aa074cda7009d039e300802c818b04ac4fa40b380160662049c00b138e260c36a4075849a2b52016c9c314c200b44e080750016271c12a89be80eb00b44e0879116ae2db44df89bd08860afc1e48bef09e219d44e2800b138e093421c88c10926270c16687771a0a319c5f184c903ca15f403a849f130618e40cc8045083619140498d390166265c4c98223084218fc6da8af5061635a401888d70c3625042858cef038622740b340b3938226fc00589c7005a09344e18075093e06640498d390f222d5c5b689bd08860afc1e48bef09e219d42498c6717c613240f28d05008a106c3228653130615f446087771ad20c846da80c50061024e00581990c72271c4c189bf0afa271421c88c113860b3444b883b13b2088c21081c30a5e2bd4445816680eb26fc00589c7005a27044e1857d0c2a1e445ab8b6d137a110c15f83c917de13c433a849318ce2f8c26481e5118227141668d051a92369c0598d390b86260c31c876503320114187845f098201d44cb8993035626d4049855b11f6015c28689031202209c1da837307a6229c19288070f2e136203ac00b138e00b44e08653130626fc4e1857d0c2a230433e87771a0a35246b484d10b8e16dc1e3812309fa171403a8d4d177a03164a08cef113a267c323874e816726fc00589c7005a27044e1857d118227141668963112e17a4525894b0b4a18e40d585e4805b270c53089c10c72002c4e38983138a10e44e182cd118206640168da7026e127c15389f3150a0312016c9bf137a2db45ab82bf08860f245ee82d50926002c0cc8c290596131c4e080b3187a11bc26481e51a0a0c742e9841b0c8a19f46b489c513860b343bb89c7069a039c4ce89b518ce36d40d8880b177e16dc214845f0059039e4df89bd16da2d5c15f844307922f7416a84930016066461482cb098e27040598c3d08de13240f28d05063a174c20d86451ad20d344e389c50cfa260c4e182cd0daa34e4187845f09a2171c2db83c7024613f45b289b51b6903163c58423080e242457a40b3801606644e28439138609340da80b3018a369a059c00b03321e5c0da89c50ba2271c46089bf0afa27043b286391306270c16680b3138a270c16689b4816736d4073899d132e264c12f81ab04820414258824b0ab623ec226820d041e031c15d8b7d0165039e4e2824d137e26f45b68b57057e110c1e48bdd05aa)))) (q (q (ReplayFast.packedGroup 6 0x941fb83f908d22fa44ff8aa501020d2c56141259306262c18440f5980a300c0d781a90472235446c8273073604941524073938e07044c5824d092e12041ab82930f260c0c4538866808f24ec4e080730016270c0a08073138a24ec4e182cd0016270448f89311302230431c81cb1276270402381c30d7e002c4df824d15aa03d20e5c331104e1e6c0d588fe8283271c0e080b31312271416689c7039e06ac2fd81cb001606a46028c03035e247c49888d5028e0dcc50284d90c722a4454082bb12120b240a0844d065d0b565488af50576242416441cf918e297207ac55902de247c37487d8808f002c4c0803b1276270c4e0824d180a300c12881cf036a011c07a85b0839f24ec45489c081eb06d400589bf049a030414080b30ed6187a039c073138e073c0e1898304a2023407a88d911aa22b20e7c1cf138907a631c87650aaa1bd2004c9250011073e0e784971276270446c88d50a2a01cc4e38025111a230407a808d049a24c40f4893b13821e4412681cf03ce28aa0f4c9f502720f041c082a911c2209c1b98b1e839f236446a80f5011a22b2039c0f5004a09340e083c100e503d61a9835101ea271c1ab819911760a6207ac6ab0a8a24ec4e0879106ae27140e7808d03320d4407a82d506ae0d8c0f486ab07be06642ea42d5938e266444e83db0ba903d601283c101e9073e4e388c113061e7a0ccc1c105aa271a08ec8110e4d03d6123803d0872271c046824d06ae0d542a282d503320e941b280f5143e01bc0e74073892a02341f8837f023a01cc50242d58386260c1a4410d93a21dec1a0810c8597211c4e342bf8566271c128848d06fd0ace24a835306fd09f64c1827c8563093c295427d8aa6131211cc3cb079d0756355854503a904b6455850d0ac2178a07ec57d02590056008801501fa271c353801707d103f64ce80fd04fa288c13f800b118226d400088cf0472030403a81c3115109f64e08a61138508e60058981118226fc2be88ab0aae051c4e1850d02ae057c3b581b50165078e30f85fe81fb03f400b801504f903f600088c707ee03dc07e89c31306005c1e081e30a16059c11c8552853f003400a8482852716642ca823c8513166439a823c850316642ca823c80b30dfc02c807313a909ee39788a884d7219c45383b484cb2d84270843b07b1098e3b587610a35096e413894b066218bc24542599156002a09dc76b0e52146a09ac0cb026a04ec4e8425584aa271a027cd4908be18542e1804e84af11244934255930629da129c9c70d7e260c41d899d0691091e21c88cc847302ec1a586ab053e0b744e3824706961514355829f01760b7408888c708a2271c4c183c103c6142c12982b3059a00a4127808d065a0a4c59087af04ee10d40638385093208e2123c34b1306094c12380bb0d560a7c16e8545078220640f18111118e0adc16689c10a5e09542b58307007a10e40c5813908b6299c53d851509b20cec48189010e620dcc3e78537132e264c3f88535104909564e0899f0315094e1e081c3038206f44918545053e04440f188c70a15091e3558025138a093c25e83c1011a27f424e84990566044412382391382267c0c54247804a093c0468759130627f424b88c70526142a11cc451059a09ac13b8239059a0cb211cc9d10a2102a60548b76830f070c24b850a814f230405340cf9022214c1a440a7938a26740c389c10d7e260c3d180cf133a260c35f87a3030e27043ad808d004a093c4c389fd0d0a06d4428885310b2029c298834b0471033e4df800b007609541668847049a10e45c480cf083d029e4c1863304a62e82051c0a7014607c211cc08d13fa261c4918af90e160db210ac0250075061e0c3800b138a0b3422886bf047209640e08029049a1ebc313824704ee0cb421a826b018e01020c3c6bf004a02343ae899d049e260c1288215015e27f409881f1014e08944e48235030d094e09c840a84a323043d14215842a06d40fb40af815202ba125c5df04ae1782043ccef0eee021c3fc4249816e08f211dcbff097e2f7420b8b58814302dc050422381721adc0c0871d07310846012888d0542248a105c5f301c107f61628059124613bc19141e9804a06f421641d5924616ba0e7c6ab01c902be05781f0836706d44d541b196da30a41f28b27097e16a42e6412f837a04ba0d6c8cd09d1068e1b085b90e1230a405c419984ba00f421c88cd140206c43ba4161811a098c24e81f682ab002c4c48beb115226fc2bd81a3115606b403b882710561834552403b9386002c4e289bf059a066401d81c102aa17ec22e8b2b096215fc3b5815714ba2cd4463861d0c3e051c4c589810611055653089c081bb2f5c5de80dc807705844e28439137e16240aa8199059a002c0f4803b033207a40b089c5087226fc2c482cd001606cc5388b6b10ea030460088ab0cee15842b241b38366058201dc9a717d618e44c486a90eb600ec37d8b6b10ea1e8436f41b382aa26fc3a085890771058653089c082ab066400589bf02c2055422e8b2b17ea15fc3b5861e82ab2984005816102aa05bc0b58651138106b600589bf0ec2187a0d1c00b137e15ec1f541618332058422e8161033229840f489c5059a002c39787330e5229740d580c1118e26820b0c19914c207a44e089c5059a002c4df857d13ca073c52e81ab0166231c467876b02ae) (q (ReplayFast.packedGroup 6 0x271a02cc99d0975002600489c4808327f414140398a4a2992013c43d0bb900264e18a61004e07041268041049a070414282811182009c4e086390102125403f813917a2223422089830eca002401c80b7017a02ec35586a713861e643498a27055223ec4e588dd127a25844e486910e1e04a201cc1c10baa00e429c4041937e002c4e1804111820b3414085fb016601d40d5809280a327f402c4027818e014404d89c30016018c0588069118222ac4c089bf0afa1224182853f004e155c07a8387028e1d940ab40f5915615f42ab80f5059a1e6c43485c90dd217b430e821701b503d652280fd104d036e26c8328818f070432189c08137270c04d8a611381026e03180bf00d20144460800b115626044df857d0aae026c46088cf04fe09044e1409b81fa051a031c1c10baa014400588ab108e26fc2be899d0b560d4c2f783c31192122424a809b0d4e270c0dc80a700c5014624483f707f21aac02880391561029601489c2811702ec0e64081804a00ea035c9170a6d01a61f781bb046100e64e1803904e209d40408495045a08dc0e08041004a0f0403583c1007a074c37e40418d7e27040058beb0bf607b201cc081092a08b411b899d0ed607042ca89c3059a01044e182cd010212541168237038200942548987078202345e880cb06a60acc456806900720ce40728043065204fc5a74041937e002c01d82591182187c2b68981108e2964052808f011603d409c89f5019603dc29d862103ba0cc441380db0f361954510844b11fa270443a8277065a10d4063804081ef0b345c4870c81eb26fc005803b04b2165430f80a50116023c4ce884714b215b416684950382286c07a8595133a002c56d88c1137e0b3429d81dd104e036c32a872b0326196401689c1109e0c7c28f829d11c503d65c4843906a604f206dc9bf133a1472052c595133a211c52c856d092a07043ac8a1b06a60dec0348a50810326744b189830d7e23042bc406b86ba188a030c43512d901461278624804316642be82c4803f03942f680da8033006400f80210529012e0df81bd011a0f04274883512461aac3e4898c800f2a3c42389c3042a20ec1ab800b011a1d7c4c18007037a06fc29e836d0222231c0c34007800e271410a800b011a093c0548047807a10e40b44007800e002c2b589c4800f27144298851042a20ec005808d049e0204003883b00160d5c02583571076270c4e28081008e30f40ec800b01ea08543af849704aa0ac45b68097034630a405c8c67093e369c1a58d69011a341469c80cd0a2a1ddc1e087b3163e0ec40ea818102862f8c6da84c903ca19f40278bd7061e2cfc5938cef117a267c052404b86960234127821503e60db44914007809608543af84971022001a025c1f306ae002c29883670096270c0df879908a202341e286270fee0dec07b80ff076e248a025c1b50ca6270c1b381bf0f32070c228800b011a093c1ab804b0a2a03fc1be821f045201ac113806100a20c6c07b86268213033445640618016023428a837f0776194c4c18367049e270c1948061026608e409a81270d5618dc11f40618b4606143b589448097260c0e189c300960ca419e8061067e168c0c282350466166c31d822b0a4d03fe04689c30a2a0c8c1be829b0c2e046a066c9c308a20f82023c451001602341278215036a09bc0238207040a080c0f98a4f093a14540cb80cc81eb260c00589c3118e2524128808d049e08540f981bd037e135a040c2150016023412781fb03e2070c4c18250808f12b420140079306154c3d24005808e271400282470f2224ec4e04005800a271c00389c5133a0204274893b000e011c4e28005138e26744e0879101ea10e40b3810912a60a3c4da844f0ed609fc4c186390c9a0eca040c04700260a7a002c047000e070407f80130176020404c875106be1b94276829f0276158c397819d1276281400280070e66011c4e2824f03820a2446a8c031382270c31c8b17059a136411081ab0a66065207fc047138a001c0e089c3059a03fc35383f707f21fbc0c48ae300ae1ccc0d58ade81ff27141668a5c81ab136c06a40f5808e10e4466800701761aac0d6801480db210c4e34047938a270c1668047118e2972023cc05180624ec4e089c30016262431c89c5059a06ac0d781a9048226d422689551766097c16a4007808e01b400389c480db26fc42e800a800f270c02380070382271c41d8198800f01b402380f5127627043c8824d05260b3407f803d021e073c1328bb3055e0ccc3e68a350546001a07fc0f5127627043c8824d1262301460186a10d3a011c0928a1d01fe0a4c16681ab039e091c059876b06260fdc5f4811392d625bc31c83a904d629ca07fc8e501321a9c18940f5808e049436a406d808e049449d89c1004a0934601883b106220e41ab89c700da18e407a893b1382271c255863901661dac09281a9180a300c0d7893111b2008400285b10d2203fc2478a9d028218c40f440ff81661dac4e384ab055e2de4012824d04720e3c1d583970ac61bd41738bd081eb28145d98751120a22bc46383f908d22bd43cc8a9902b61eba036c9c1138e2de4059876b0352301460181af11aa0f8c24088c707ee0fe42478be9047203d431c806d00420abc08985b1073e158c34883270dea1cb402b80ff0b1d01b65028bb300da24145234141938e) (ReplayFast.packedGroup 6 0x13a43ad863910b21ebc14889c281b7271406d81c9038a13a423940db892a049a06bc1c1138a0fbc0c34099801222ac04c40cb810206ec24a89c50e36032c0fa834b040e049204cc0091062225433989c30b160264325819317d607b206ac1bb04e202ca065c6370a0102ae11989c481332714166864080e727144b986a680cb18b40d589ac8013064c0044027985222f411c83e518a2314c46c893105cd007616b8014801300744e28027001207044e180b300ca1ccc397875b1336265431c800b09520b340de8b35039e06ac01e830714c20054082844d0aa21a1c33680d712f61a74350805713a629941c4835f027a2742032c00b138a2cac05d80bd0d4e05f2013c765004d01566778286804f27140058027165602ec05e86a702f9009e004872f0caa00744e289c3059a0704013819306a604fc032898b03561542021c5770c1d009e4e281eb138500764e283ef094e0d4c0884009801227140058b2b017a10240be40098012271401389c28013270c02180090caa1d6c06d84e50039005e3338016803b271400581c1049e18e4040819306a62f440df868100ca04e400e8b43120a238c57a89f8808707ac4e2401d8246096a00bc1ab0bc9002606d8da71ad200241a689c3001627141668017013223943538a5c802f1ddc00b800b1a922db40218495011a18541e081ef003a29844e281b7010230a40c98c3d117a3414005825d17ba2fbc0908bff08362cfc0e0823919de095c33d83b1015604545c98b5908cd010e0408c2917ba27b405c89c516da06dc35b87770b722984682812109921fe200bcbdd13da020461480b90b7227140058d491a721254046819306a6185461e85c3002e0f0404a818d00861fdc5028bef16da0e641118bff117a0ff426481e4801335a400484d101b60352004c00b138600240908153077a2db2004c00b00aa00f44e2843919de09643c780db0012197c32e83d916821f7432481a111b900262ca805519de270c065800904fe282a004c75b0c7233bc4e18a610d0e074400589c5037a00f421c82cd04b21e3c32587dd0e6e29740e7834f16260a5c1fb86a1165a115c089800900e5032e00589c50196096453082cd1682130c13f8b3482a727140408c2917ba27b405c81b70d6e2f8c0a98173060d04860408c2917ba27b405c89c517de04845f78081001602644e288e50d4e30a45ee89ed0172097400281c1151a0e640938c3d0d6e22f41a38c5103ce28aa090cb6d036e2ffc35b824b000a1632065c4390c721aec46281a50c21015668281fb1386002c4e28b3f06a601545b6809911ca1a9c0f84055938a02040c98c3d08be002c1758353011a125412c825d17ba1d6c6a48c29036e2ffc45e8055185223644988bb7047225042a081f280ab2f1402a8583038205f40cb81e90b2a074c29c83f7094a032c0cf8429128208e42d4804313d2119c5ac80ab143614545cd8bb7055e143437685e707a60c42021c00b0102023424a80990085015661483e51282048402a81f28253137c09441fb938629845f741538b0624aa055c83d0c72054c0558aa510b20c7c41581fb0c2109664e2800b04b20bac1a9808d092a07040bc84a50016167401e88ad14220d3a12cc08104ba070412b418d8016023401e818d032222b20dbc1eb08c500ee2e285f1036e00ea06dc1431389010e219859e8037006c02180da84af12541d741a190c2216c0d0425588521822128c2cf12e1092e61483fc849302341e080e4848f369c26884c101ab36d46d3867d01a907ce21481f2847f34e430a85ac83f704e40df402f86361aac1a5802f01ca07ec191849700dd08e65fd8005178908de1658357075a002a06dc9c3059a036a0d7c357035e26c446f41bd84ba04ac51540dd9a72037206ac80b08f200ea028c05106f5008e1278248803b008c00e40178022005c06a40c5837a0094062401380260a7a0cbc24f004a261a01dc03b032e16da11ac89d0b6907b60f689c483fb00940fe423387de002423f4231835a23d201cc03d007108b645c824a836316f40d8422b8caa1332114c24f136d04b63b2812c823b067408e89c6844f06743a740a1849e0282110c2571389087e24a8251138d086621789c482a705440a941ff849e12f2094c1c1025107ee0ce8726835f0d5c0d7412f804a04ba0c7c009031d07ce2fa845e82fb00240be41f1801222ba0f4c0090611077601289fe83a7009455641cd86b6002440e41218242270a0e5c0250f2d06fe012875e835f0aa442b838280cf019c0f241238c6207a2062c24d018901165f789c1097e011201dc123078d0096012803a835b009401d41238246002428b405980b2271a003c007138d029e05389c6819f033c4e3406b80d6271a0d4c27d138d068e46089c6833b260c4e340dd801203720b8c00902e1065e004856e832b0024195409d813a271a0c9c0090b75062628c89c6830f002425a41858586271a0bdc00902f505e6004848082d305e44e3415b882e271a0abc1ff138d050e00487ec82832e844e3413f80120c5a09ec00916f104ee10c89c6826b194c4e3413395b6271a094c00908f5049e0048a9c824b00244d1411b801221c2088c00907c5043e2a989c681ff21444e340fd88aa271a07bc853138d03d649b89c6818f1b0c4e3409b9292271a049c6c5138d01fe41d89c680d323044e3406392c2))) (q (ReplayFast.packedGroup 6 0x2c02889c10ec2006c4e18063004201dc014824f011a03f4087848d01ea01c403f83c10d92023c0838085019e08ac24b80db01861c5c17e813901a5023e27c82c08083002c04681f703c20814103810a80371654005801b011a0f044e1806300a2270401080fd0eb6029c07a807100fe044442c84e30e6e00a4364401b8016043c69c805117de06b461483dd011a0f0468289c3010e018c0208da7138200844e28b6d099e1adc07e80cb014e03d46a4835700e201fc08886150b862dcc00280a5022a35a43648105069a16341f6805508be091c2688449007603a421f801b0016270c15c808d078227142578a1b02c5006e61e82390762006c5cd40599386112415c868e80830164020800c80bb02c404240418016093c012849f011a271405f80dd05b60f0421882a700ba1edc4e6811f0082070c16c841e80a3002c08783c1042a023403180fd004203d403f807106ae032c4e2821f00a6063441a8637011e0d2c12780d7014a248c028411180160f041ab805711910116214804481e703cc1234009801208da02cc00900b100be004802e800f002400340a78012029a087c00904a5013e004804e819f0024067406b801201aa083c00902390416004823b138d040e00481a881ff00240d140fd8012067207dc009026e271a07bc00902be271a073c00901ce271a018c009006103d60048348813b002404e40f18012161c4e340e38012062206ec0090309036e004816881af00240ad40d58012055a065c0090fa5031e00488c1138d030e00481408183002423240bf801204ea059c009053102c6004813481570024099409b8012278a04cc0090f9d01b6004806c812700244a6409180121f42047c009044d022e00485fc810b002448c40818012043a03fc00901fd01de00480fc80e700241654071801203da037c00901e901a600480c680cb002404d4063801214b202dc0090125015e004807e80a7002403440498012018a01ac009158100b600487a68057002454789c680430024038400b9386002c53089c08017002400580690a06271431c89c300422bd41204021801226fc005857d013218e43b288ab05961584281882702da144c010800b137e15f448288ab0eca241c06081e2804315a411785eb021d003e08b86a2801300244e089c3138a1144505400d934a002a004c02d138a002424a83530eca270c1668639001e0b841568057004200340e0802a804326fc01a80651312209c0bc84a70722060c46381f0801f00342be8021009226fa006c00f094e270c4e28449005a00342ca8761059a0024455806500a6003c004800d1386271422483ef005a165416688ab08a6015c1c6811a80a722a431c845313f6030c2b0898902ba01dc55280570dea1e1c1c68865051a05ec0bc828b092e159a007c02d001a16544e289c3059a002441888ab001e016c25580b1011600f408380530251016e061807700dd003e016800d03260552006c9c5001a270c1668777010230a40168b6d012e02e42dc8cef00e6118c35b87f3001e00246b48c6702862f8c6d383f504ce016c0c9808480b726fc2be8d0512820954214805b07de1124313405b82e2064c2098c3d074e1d940ae82ad00b611d41634085805a002445586390ac21d944c4815d0dea02140e085990ba902161568841045101ce53089c280930dbc015402d805a29844e1402d809226fc2be808118522fbc2b8800d19de0f745ab80910d6e1fcc4e289c3059a1ddc33e800f001235a403980851b6a00b46d38193187a026445e8d0512821fe406e8267068e286c5db4085892a06544e24073809226fc004885d1386002422e80d504f5012602481c1005501be4548beb13122a9441587a1148a21ac41340658012070c0dd88a8809302dc4e281c1007a14e4024810301e2270c53f825101c61a9a022c609047d003e00780450102271412781c1001a00f421c84950782065c124806f0cfe270a024c009138a070429c8b2b087200f4131824f10ba1ed4397873314ba2cd4463817f00ca023c02489c2805702341a9802a80ab270c6828054808b003c00481931152070c31c8989137e15844e18b2b096e21741a980ab02fa00ac0aa808500e5003e4e1800f017626fc4de8b570102160c5308045017e2db204cc5e7025901d6046825d14360102015c009042612541c58178801f270c00780fb13860704059400f8b0602045b6800f137e2d5c4de8a6100890046166825d007a07e4401400f938a02f435382cd14b900364e1800d059a2712006c00d001222ac015824d0382003c1ab884b138a231c1fb83f9031e12c403a812517d206ac3b58293131626fc467816503c5003e0068009115600ac12681c1010227140e781ab096201d450e81250ed60a4c467898b0f26059400e81e3137e1104241400d801222ac015824d038200340078011138614945f48bf515aa0a4c4df89c50ed600d437681cf035628744678147131607a201ac8ab0aad00ae04c89c501b60fe401582e305d2150a015c00901321254015835b039a02141c5859c8057270c06d89c5051e09fc353803506961144015408f8c6a053c2c28b228057035c004819b138a036c1fc8105118e1f5421c84950eb618e44c48aa50222023c065802b0945023e0408a870abe023c37f821b03e904465f58859134104164e284390012070c0dd81c917d6) (q (ReplayFast.packedGroup 6 0x2ca004c7c70f8a001e07e80228003000453089c28003270c0058001138a0b3400d8027000e00f44018a23003a004c18a844d00720874062400780160004003806f00b6070c00889c5059a270400d89a50c72007457181bd002e039a003c00b002234e4012808d138a0b345f78c2900122db4231801b18ce025c05c839d17c6012c4e08d69000e03f400689c5059a26d2006cdb50cfa014c454802d001a125c04a8da7009e00ac0d5830a8057006c6338025185200245b680970172118c1ce8be3187a22f422c8b270c55004600580110002271416689c1004a007407f8033005618e40e186ab111a06f403580178cc2005a008c00b138a0b3401281db1426288c1ba8033089a070c0084001800e03f44e180010016270c4e2800701fa03d402d8069187a0094614800916da118c45e89c10eca2fbc00d8c67000a2c9c0d88c5316b21b642be82350cf2286c5db40018002022c69c40018016001c07e80f500b6066401280091382093c01a803100ea00bc0838081092e023400083c113fa011c0fe81c70d5500c60058035000e03f407a805b00d206641278025006216642c98979005e041c0008497011a0f040224031801635244e282cd000e2fbc0128c2900122db4231801b18ce025c05c839d17c6012c6b48d0508360c3c021803b001a00c422f82470f26112402c82f105f2036c21188c70135011e04a800a808b27f404a81fc8077001c07e808a806b001c07e80f500b601a40128c2900122db4231801b18ce025c05c839d17c627042be82350c5600c400580090afa001c2b088ab0fb216cc44340318036319c0128c2900122db404b80b908c60e745f18cef04ce1ddc5f7804b1ad2341421f89410826011426884d301d200c403e803a8067001c07e80928013002c05b80090066125c0038167016500ce0048497000e03f4029802c8013002c00d8025001200cc127808d13fa02b40e180af0146002c00489c1016e04c44a98159044a03ea004c009000e03f401a81c3012500d6005801b12cd00ae0058035000e093c07e802d00560262019c00b016e09d42e7402f806a001c06081510205008e04080f480130024017802305fe00cc00583c1016e001c12788c901b60d44491806d016500ce00583c1049e023405b86c10012008c17f80070d66036c1bc81d900da02ca011c00b0066093c1e0808d016e039407580ef01121b042918009005e2714023805100460b4400a4023801600bc00d89230045014600380fd01ea03c4034805b0a01011e005801b0556248c011403380160f04127808d016e0224360802f0036091449183a30f6500be005801b078202344e280b7049e1fbc01980e501da173a004c00b078202344e280b7000e093c00d80090d820a8c04a83a30f66036c24e8499005e173c136810d06860b4c491806d016500be00580b704f2173a015c1c300d9009e00589c5049e0182004c00b078200f4050400780160094614824f187a006c633808d000e2fbc1ee800917c61adc0c0846307622b645b680b7078204443604009801601cc6b4805700120d5c015802f017602f40038bef1a9234e430a804b0b86009c22f80f3138500be00580bd138a127c15e8211019100ae00489c30016015c4e28025011a00ac1ab824f078204440de803d03fe0c1c51582cd0492017c06388ad086e14540ef807b0e6200ba00fc00b00ae2714046801b06ae093c1e081bd007a07fc1838a2b0316092402f88ad0a2a077c3988be88013002c6b4805700e6009c22f80251852001c5f783dd0c2a271469c8d490036007c05b8b6d08c6012c2e18009000e011c4e040098012091c15b80630d55007e02b8073004e117c00d8c67004a30a40038bef0ae2104400f81e5047d007e005800713821d9403f8071117e00ac1e080b1010a25e402881c3003e270c00389c100ae00240588085069635a44e2824708922b2c10c404b8036319c0128c290ae210440f2402780ae0d5c013804b00ae001c4e08d39008e0152025c00b016e0f0404689c5049e00f406881ff011210da013c057000e270469c802717ba011c02a4027800e2db42318bef1382015c69c801b18ce009461e8bff004e18aa023c99f00b9001e00381310016271401280070096070c046824f0152011a025c00b000e012c02b8025011a00ac1ab824f01fa00a4491821f13f9001e00580570782012c0438083138a02341ab808f00ca024421b85150e6207544e1800708a20b3409c809f0b0206ba048c9c50199023e01580fd043e002c02b89c506ae0234084404b8016006c05e824f047a002c1a580fd005601c402b807f010201dc4e283570095021e005805706ae0eb2041c00b138a15ac02b807300360d5c005812b026202344e283c10322063428a81df0f662fa203bc0910f4501d60a6851301ed0146005801b004a015c4e28d3900e60d5c0a68149029603f4614851300a202dc5b680970172002401486ab037a13dc03184630256001a031c00b138635a46a486151a0a021c2e182cd004a30a463386b717c6015422f8221048d01460058057138a009407e835700520d2c49183c1011a270c0478111043e01d415f401f8016006c12782450a2602342ec85db020221f4041801e8053002c04683c1043e20d2010c00b159602d4355401b9386029c03180511382008400d865d0cbe021407e80f48037) (ReplayFast.packedGroup 5 0x10016006c4e189c5036a000c16b800515c5000e00180058016000400d824f036a29f40128670800700040058003138a006c0da801515c5000e00580010012006c01281b5049e03f44f080130b3202ac001888105be0f4c45889c3000a003c000800d01fa03d437186e70dd6080410182051466014c05982bb0572291c479804911a609fc18c87810bc21014003400f80a60fca006c001001603f40da824f004a081c02983f2800b0004005801b1382093c49440038016000400d824f000624a44e040038002002c4e18357001227140098599015602ec05e824f004a06d4130808d000612bc565844901f2035400680050002002c25780d50572006c4e289e10eca01c402b807f06ae02ec05e8599011a02c445f808507820ad4289898f09e60084116803f086e04640704005803e072c0ed814506361e6406c804d06460f4c0d38037110a038c3ba83c3001d000e000800b003627843b2807100fe004c2cc808d0012000c0b5816f0aaa001405888bf010a0f04289898f09e6178401f820a800b0004005800306e6004433e8db5003627144f08d0500ae34e41ab8009002616640558d69004a30a45b680970172369c046800518ce2f740e581770d6e019c5f1804f061e0f945ff8bef032210da001c0010016005c005800100ae0d5c00480130b3202ac012808d036a093c00180190002002c00d89c513c214340018765138601c400480130b3203f424b821f020e1bac2f085d70bf2075c1e9821702ea027432b81ff064500664fe804115e1005e004801b0026166405580fd049e06d404680170002002c02980fd1386209c523801b13c21d9403f8357036a1bac04085130bae0f4c1ca84b0802f087c0ee82010485004e4e1800b0002006c1278025002227140d989c113c206d40468245040207dc24b801300e2041c289859300e608341ab820902720584107827304d21dac07e8261149e0e841b4836b00a6087c1868a7b0dd6241448385e10be61ba406f40138016000400d8025036a093c0468245040207dc24b80b28023002c0008025011a06d4127877904022714000800b0036093c046812f036a091405e80bb0d561e2c150850713850026000800b01fa002402b8079138a01c403f8357004a06d412783c11386004c3e3864901020d9c03b8029107e004418d4013801600044e1801b0012009c1e081b5138a01cc1ab8a7d001600041278025036a0984046826904e60804107820d03ee293c1d0836b0619004600580bd0371003600082730ae50026000800b049e06d400483c113860b6c006823113890036000800b004a06d41278019092e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800400000800000800000000400000004a020000820240000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800400000800000800000000400000004a020000820240000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800400000800000800000000400000004a020000820240000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 45, 53, 59, 77, 85, 87, 90, 122, 159, 183, 206, 219, 229, 231, 234] 0x4a00800400000800000800000000400000004a020000820240000000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
