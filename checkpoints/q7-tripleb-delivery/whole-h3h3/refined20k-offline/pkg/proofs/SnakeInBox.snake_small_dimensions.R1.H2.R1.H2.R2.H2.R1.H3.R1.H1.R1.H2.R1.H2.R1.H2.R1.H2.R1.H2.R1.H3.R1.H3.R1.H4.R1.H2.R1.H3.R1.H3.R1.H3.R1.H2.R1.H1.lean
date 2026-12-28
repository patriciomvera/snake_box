import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1e61cc29833) (leaf 0x144858))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xdfdb824c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17e2bc4f88f)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11161b268)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x5702e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14f86e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xfadee25c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xc357f2fc)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13d84a)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xca15424845) (leaf 0xeadce252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb2d5e2ba)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11ee36270)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1422741081d)) (.fork (leaf 0x13a2644a893) (leaf 0x15687c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x105e04262)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xd259d338)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13a66d4d8)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63cc71873)) (.fork (leaf 0x108175) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x128820)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11762726c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x15222414809)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xffdf83ee)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xcad8e240)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x134e624c2)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x110a1f)) (.fork (leaf 0x20220430841) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf25dd256)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbbd702de)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x126645274)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0xde19c27847)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x63e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10c611266)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xd9dac248)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x14167b284)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(finish h)⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d432855) (leaf 0x14585a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe2dbe24e)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c5d89b)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11462126a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12f82e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xc758723e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x132e5e27c)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021f43685d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee5d53a8)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb6d66234)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x122e3e272)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x108153) (leaf 0x10960b414)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd5da4346)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1418d2)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc33857) (leaf 0x148860))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xe75c738c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11ae2e26e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xea1541a815)) (.fork (leaf 0x1a224446889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x102dfe3fa)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xced96242)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x137e6827e)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023c470881)) (.fork (leaf 0x15224444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12d82a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xbfd782ee)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12a64d276)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd219c32863)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10e615428)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xdcdb224a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x1438d6)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0xea1cc32835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe0dba24c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17e2dc4f897)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1358ba)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xfbdf03de)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x11f80e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13065927a)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xecdd2254)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb4d62234)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1398c2)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2744a893) (leaf 0x15787e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x107607262)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd45a1246)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13b66f4dc)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 39 6 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1dc39857) (leaf 0x1478de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xe65c5388)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c668cb)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x118e2a26c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14224447889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc214427849) (leaf 0x101dfc260)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x121892)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x136e6627e)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023fc70881)) (.fork (leaf 0x14624c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf45e1258)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xbdd742e6)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x128649276)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c2884f)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10d613424)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xdbdb024a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x14267d284)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ea1d432855) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe3dc024e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1622bc568ab)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11562326a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x14620c11803)) (.fork (leaf 0x15e27c4888f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfedf63ea)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x120810)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x133e604be)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf05d9256)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xb8d6a236)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x124e42274)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x20230440841)) (.fork (leaf 0x13e2644b893) (leaf 0x2b9))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x10a60d418)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xd7da8248)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13e675282)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 40 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021e43b839) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1298a2)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb0d5a2b2)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xe619431823) (leaf 0x138840)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x4207c0e81b)) (.fork (leaf 0x12e25449883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x103e003fe)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x140850)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x85)) (.fork (leaf 0x1922a444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xf8dea25a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11e80c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12c651278)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023e440879)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x110619268)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12689c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x145e84286)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023c4748d1)) (.fork (leaf 0xf21d439855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe05b924c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de33c5788f)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x111e1c268)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x6d05a)) (.fork (leaf 0x15a2744688b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xfb5ef3dc)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xc4581300)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12f65727a)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14a864))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x12a824)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11a804)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11fe38270)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xda19416825)) (.fork (leaf 0x1aa2644a893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xae15429813) (leaf 0x106605262)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x123816)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13ae6e4da)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 36 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc33857) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe5dc4250)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da394668c5)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x117e2826c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xba1340e80d)) (.fork (leaf 0x15e27c4780f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x130830)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xcbd9031e)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x107169) (leaf 0x13f8ce)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14622c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12c8a8)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xbcd722e2)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b846)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xda1ac2684b)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x10ce12422)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12589a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x141e7c284)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63dc798d3)) (.fork (leaf 0xfa1d42a835) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe35bf24e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3945a8a5)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x10815d) (leaf 0x114e2226a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11620c05803)) (.fork (leaf 0x19a2b44680d) (leaf 0x151872))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfe5f525e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xc7d8830e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13365f4bc)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12b826)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb7d68236)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x13a844)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0xf61cc1d833)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x2b5))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x109e0c416)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x124818)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13de74282)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 14 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 6 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe7dc838e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc6d8d3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11be3026e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1035ff3fc)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x122814)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13866927e)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x20238460881)) (.fork (leaf 0x15226444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf7de825a)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc0d7a2f2)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13c8c8)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xde1ac33863)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1348b8)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xdd5b324a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x145683286)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3d479873)) (.fork (leaf 0xf21d432835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12781e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c4e89b)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x113e2026a)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2744888d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xfcdf225c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc658523e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13165b27a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021f43d86d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xeddd4254)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x121e3c272)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa25449815) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x108e0a264)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd55a3246)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13be704de)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 36 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc33837) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xe6dc638a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be36c678cb)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1378be)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xba1540e815)) (.fork (leaf 0x14224446889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1025fd3f8)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xcdd94242)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13766727e)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023f478881)) (.fork (leaf 0x18628c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf55e3258)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x11d88a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12964b276)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xee1cc2b853)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10de14426)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xdc5b124a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x142e7e284)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x14685c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe45c124e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc5a8b3)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13683c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x12222408809)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xff5f73ec)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xc9d8c240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1346614c0)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2022043c861) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf15db256)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xb9d6c236)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x125643484)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xea1942a845)) (.fork (leaf 0x16e27c4c897) (leaf 0x2bd))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x10ae0e41a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xd8daa248)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13f677282)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e43a859) (leaf 0x1498e2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe9dcc252)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb1d5c2b6)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11de34270)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16625449883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1318b2)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd1d9c244)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x139e6c280)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x87)) (.fork (leaf 0x13623445883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x12e82c)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc2d7e23c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12d653278)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc4087f)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110e1a268)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xdf5b724c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x146685286)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de33c5786f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xdfdb836e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be33c4f88f)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11161b434)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x6704e)) (.fork (leaf 0x15a2444688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xfb5ef25c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc3d802fe)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13d8ca)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xca15426845) (leaf 0xeb5cf252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11f637270)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2644a893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x105e04406)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xd2d9e33a)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13ae6e280)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 21 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc39867) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1288a0)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba354668c5)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11762744c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19222424809)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1005f93f0)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xcb58f240)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13f84e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12622c41803) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12c828)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xbc5712e0)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x126e46274)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xee19c2b847)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10ce12266)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12581a)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14167b4f4)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63dc798e3)) (.fork (leaf 0xfa1d432835) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe2dbe37a)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da394568a5)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x114621440)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2744680d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12f8ae)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xc758730c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13365f27c)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11b806)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x12363f272)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b3))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x109e0c264)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xd65a5348)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13d673282)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 3 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee19c2b837) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe7dc8250)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11b62f26e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1a228448889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1035ff260)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xcf597242)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x137e684ce)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023c460881)) (.fork (leaf 0x19224444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf75e725a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc05792f0)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c848)) (leaf 0x3b03e0700d91ac3204c058)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xda1ac32863)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x134838)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xdcdb2362)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x144e82286)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 8 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xea1cc2a835) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe0dba372)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee35c5b897)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11361f26a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744888d) (leaf 0x150870))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xfc5f13e0)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11f88e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x130e5a27a)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x102a03) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xed5d3254)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xb5563234)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x12163b272)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1328b4)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13be70280)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc33857) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe6dc6250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c668cb)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13783e)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xde13c1780f)) (.fork (leaf 0x1a224447889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1025fd260)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xcd593242)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x136e664ca)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023fc60881)) (.fork (leaf 0x18624c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf4de2258)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x11d80a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x128e4a276)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb215c2a853)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10de14266)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xdbdb035e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x14267d4f8)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ea1d432835) (leaf 0x14d693524))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe3dc037e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x115623444)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x18620c21803)) (.fork (leaf 0x19e27c4888f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xff5f725e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x120890)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13466127c)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x2022043e841) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf0dda256)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xb956b236)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x125643274)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xda19426845)) (.fork (leaf 0x16e2644b893) (leaf 0x2bb))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10ae0e264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xd85a9248)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13ee76282)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43a869) (leaf 0x149862))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe95cb252)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb155b2b4)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1388c0)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13625449883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x131832)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xd159b244)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1408d0)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x7)) (.fork (leaf 0x11e23445883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x10114b) (leaf 0xf95eb25a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11e88c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12ce52278)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023f44087d)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x110619430)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xdedb624c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x145e84506)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 20 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xea1cc32855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe05b9370)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3545a895)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x111e1c436)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x72064)) (.fork (leaf 0x19a2744688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xfbdf025c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xc4d82302)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12fe5827a)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61cc3583b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x102145) (leaf 0x12a8a4)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb4561234)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x139842)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x15a29416825)) (.fork (leaf 0x16a2744a893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x106e06262)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x123896)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13b66f280)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x14785e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xe65c5250)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c678c7)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11862926c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13a2340e80d)) (.fork (leaf 0x19e27c4780f) (leaf 0x153876))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1308b0)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x121812)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x13666527e)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023fc78881)) (.fork (leaf 0x18622c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf3de0258)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xbd5732e4)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13b8c6)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xde1ac2784b)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x10d613266)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdb5af24a)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x141e7c4f6)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63dc79873)) (.fork (leaf 0xea1942a835) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe35bf37c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x17e2dc578a7)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x114e22442)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x12620c09803)) (.fork (leaf 0x13e2444788b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfedf625e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xc8589310)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x133e6027c)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1021fc3b83f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12b8a6)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xb8569236)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13a8c4)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1722dc1c837)) (.fork (leaf 0x10f195) (leaf 0x2b7))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x10a60d264)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x124898)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13de744e6)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 40 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x129822)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc728e3)) (leaf 0x14227c4d81f)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11c63126e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xee15c1b817)) (.fork (leaf 0x340580a012223846010) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x103e00260)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x122894)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1386694d0)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x5)) (.fork (leaf 0x19226444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf85e925a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc157b2f4)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12be50278)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c440871)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10fe18268)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xdd5b3364)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x145683504)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 20 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63d4798b3)) (.fork (leaf 0xf21d42a835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe25bd24e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c4f89b)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x113e2043e)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2b44888d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xfcdf23e2)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc6d8623e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13e84c)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021f43a86d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee5d5254)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb6565234)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12263d272)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2744c895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x101153) (leaf 0x10960b264)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd5da4246)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x141852)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xee1cc2b837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe75c7250)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11a62d26e)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13a2540e815)) (.fork (leaf 0x16224446889) (leaf 0x154878))) (.fork (.fork (leaf 0xc214427811) (leaf 0x102dfe260)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xce595242)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1376674cc)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023e478881)) (.fork (leaf 0x13224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf5de4258)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xbf57723a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x129e4c276)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x20238440861)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10e615266)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xdc5b1360)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x108a0f) (leaf 0x142e7e4fa)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 4 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x102175) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe45c1380)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee3cc5b8b3)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x116e2626c)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1322240c809)) (.fork (leaf 0x15e27c4788b) (leaf 0x152874))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xffdf825e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xca58d240)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x134e6227c)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x2022043c841) (leaf 0x14c868))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf1ddc256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xba56d236)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x125e44274)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xbe15c27847)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2bf))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x133836)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xd95ab248)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x142854)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea5cd252)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb255d2b8)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11e635270)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x185703604))) (.fork (.fork (leaf 0x107151) (leaf 0x105603262)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd1d9c336)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13a66d280)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x5602c)) (.fork (leaf 0x15626c45883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x12e8ac)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc357f23c)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12de54278)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3345688d)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x110e1a432)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xdf5b736c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x146685508)) (leaf 0x1e23bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x124e62f838918c10c2e657830b19611236307860d0501122e30586090501121e318891f0c5107ae57981eb15e912163fb87fd08c6221a241c693107a1f5a23fc6890db911f61bc88e306f511ee39c828088f3220c14c88e105290a6614c8882887f0c2c21f411f823e15fc443447784420842231c329076509c6138846288eb21fc24785d30b7511ce428862688e30ae430085710add11be421882688db065c10842fb8422235410542f785f60bdc141442785f2109c176417582ea2202235c85710761fec4314469905a24d441444678656100a232c7950f1e224a231c26f04fd118616582c904fd117e14f82a5050511766688ce086d30da45a9445b86d22d4222bc369169d11561b48b4c88a30da45a54319863229ba227c31914d9113618c8a6a887b0c64534443b8632299a191c32314c110e61918a5e886f0c8c52e442f8646296a216c32314b10c961928a4288330c945204413864a28fa206c32514790fd61928a3a87e7002c51943f186da277a1f5c36d13b90fa61b689da87b30db44ec43d1830e26f21b0c36113590f3e1b089aa86c70d8c4cf436f86c62672193c98f06de0c9c4c043ab86de25f2097c87b025d024643d809080a721ec029403b90ee00ea1d4c84309a618521d3c26b076d0e7644183db04aa0a421cdc5cf0aee16e21c8c55b0aba224a026c04d0092012c2a0866f11010da65a3800116910d7e31986350c6e18e414283578e321c74449433782e62202192ca37057228e2191ca5514ae04b62c2812d11010c8652288c7148d0c6653182dd14c906265118a21118227e2066c0cd1419002e0058a1d141a0c64005833906da28740c489cf13be27c4005836d030e28740c48a1f140a281c4fc89ed13ba0e444e6431993c622fc4f24189941a271445a89c680170e6c0c4836d13c20ce44e9836913860d844d9832306420c9419b83570632002c66f8cdd1285002e005895086330c644af435786ae25a219bc33712ed0c96192898686430c844cb432386be26920c4c36d0672061c1b0836313ea27dc4f289df139e27444e389bf135a267c1ce8327064625fc4c0897b12de06244b6439d931e14ec4c5439b86da0ce40c38a09141627e41b889f113be27441c8c9bd136a22bc4db437193f2278c45d89e486df0dbc4b5828912d90dbe191896e86db275415d89d68673061c1b489c0830f0db41b78339064e0c8c4c88993131625fc4c0897b12de061c4b6436f86c626821b6c361135d0da61b4836306be268a1b4c36113610d8e4cc800313350d864d3828b13510d7e190833913290c86192832113090c9619b832512e90cde1ab833712cd0d5e1ab835f19ba336c4a0435f8016253a1abc31912b90ce6190832713050c86192832112e50c9619b832512c90cde19b833919b6336449f43398016253219bc31912b50c9e190832312e10c86192832112c50c96192832719b2335c49e43278016252a192c31912b10c8e190896106460c9466a8cd312710c96005894686470c644aa432186420c8c66b8cd512750c8e00589488643255c18cc87b12a5002e43b89448013002447e800a8623002447d800a8617002447c800a8603002447b800a85c30024477800a800f002446c800a800b0014451800685bb001445080068577001444f80068007001444e80068003000444d80028573000444c80028517000444b80028513000444a8002850b21f443c888e850721ec43b888c850321e443e888a84ff21dc43d888884fb002c43a800884f7002c439800884f3002c438800884d3002c435800884cb002c434800884c7201400542618d5e001a12fc6ad000d0976355800684b71aa400342478d4e001a122c6a1000d090e3408002847f164c00342398b1a001a119c58b000d08c62c48006845f15b4001422d8ad6000a114c5690005089e2b38002844b13e400341e389ea001a0efc4f1000d07162778006838713b400341c189d6001a0dfc4bd000506f625c8002837712cc00341b78962001a0d8c4ad000d068e2548006831311f4001418788f6000a0c2c00708f200120bbc00708ee00120b8c00708ea00120b4c00708e200120b2c00708de00120b1c00308da00020aec00308d600020abc00308d200020a3c00308ca00020a2c00308c600020a1c00908c2002a0a0c00908be002a09fc00908b6002a09ec455001104ee22780088273113400441378876002209ac3f5001104ce1f98008822f0c9c0044105864a0022081c32300110406132800481d3098c00240e384c2001206dc25f0009036612d800481ab089c00440d1828a0012067c143000902fe0a08004817b04fc00240b9827a0012053c13b0009029609c8004814704dc00240a1826a001204fc1330009027608080008137029c0024099814a001204bc0a300090256050800480df027c002406d813a0012035c09b000901a604c800480cf025c0024065812a0012031c06d00010186035800080bf019c002405d80ca001202dc06300090166030800480af017c002404780ba001201fc05b000900d602c80048053015c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x162c2c48cc48b170fc46664301860232242c58c7e86030c0464945878b0e321c2c58c7c8b0f0c04648457f8afe32142c58c7a8aff0c04647445b88b61634617445b85c230e222bc4570b1a30b222bc2e1186d115622a84570b0a2dc222bc59116fd11562c78b8c889b113422a858516dd11562c88b7c889b163c5c5443d887a11342c28b6c889b16445bd443d8b1e2e2221bc437087a16145b5443d8b222de221bc58f170d0da61b4843707e62cda21bc593168910be22d842f07e62cd2217c5931685103622b840d07e62cca206c59316810f6622a83d907e62cc21ecc593167d0f3e1e7844d015e293421b43cf94e229da1d5c3ab087a10bc2068a4a875729c453a436f87b215fc2c383cf06de0eac2d2461599020f7c641460f8f8e15d4300856e8c1b217c1d844bf8516131425f44cd8516133425f456588560f42088c0010ac9041e15c832f0222041a2f9c28b00ee0b1403844ab8572049c08344a1851612821cdc39b10fd104e41f87c5104d096e12d825f082612aa2b6c2ef11c60bc205bc0b70516022c162819d0ad90266033809905d917be4428783121e1e2a054c2bb015117362e688808b97172c44045bb8b7621fa2f6c0010d0517ae3ec888688a70c4422944fb857613ea097c12d025d02462748090846b000411a45e78f1622122f1c78311090d961b288868bc30ae4083459585ba16522efc28b00e100ae144802a8bb71e244424267800a099a1b3c367110d0dae1b5888682ab055443f415182a221fa0a9c15310fd15be15c856e8457001c11545d98f022212149c293110517563ed88868ba31f7444345b78b6e21fa2d9c5b310fd16b63ef888685370a6c44142918522220a24ac7d5110d116614584be8013002422c44878c6a121a209c92b0dc10d8e44387f7108213da01cc039092a21fa057c413015e28ac5168a23144206240778a0d142227f41b183e993c6279428b8884815f0fa450685d10b5a02bc1b189ff13ce0f642bf8587079e0dbc2d283ab12f2229c4bd45d187d228342d689f913fa0d8c057c9e3015e27920a7c14f10fd1726139827504fd171e219812b030d17164428781125613d22e1caa50bae2a9a241c483110d16e619a827e8b6b002422284588b4b16944c643e987d2285226dc4db194916c626d8ca28b5b0fa450b45878b0e26e22bfc57f1391095e441825707ce140a2d5c1cb1192073a2d4cbb9054e2eea2d3caf30c762bd22adcc010ec6300a29acaf30c822bd2240c8850f3a13943c186b9050111ce13b878288cb17940c98285000a0a0a1f9cb2d0ce62caa1f5cb0115e6235c57a43d184aa0df21b8c33f07ba0db61da88e507590ce6442846509e90c9606488a5018d0c8e273847286430f8c1dc431989121b7217cc1af035a09fa0d8c1b103761b6a15bc4a5052f0a5c441418787ce156a08fc2890901047608e811f10fd033617c82f5112102ee5dc82b71775002e19085a706320c8c1b08a53064a0fac1e8800b030e0ce41b68a33144228d44f18371019a278c51080bb136903364de89d1019a27945118535138d03364ef89cd13ba27cc50280cd14310f461e889ed07e6062450043eb87e606241f58a051436002c51a45a794e229ea190ca8f151a169c53e832114fd169e1b08a4f0872113c20cca7114f10d8620c85a707d2286c1b083eb140d169e51883e9142a28345178a23118628821f4c361140628041b88363864e27a21b0c32707a227ba193c3e90b4e16a41b083630b4a0c9a2d4c5871375169e2bf89ca8b4b220c2d2898b094a26222d2c881131601444c445939672001c59d459196e600145ba458f970209dc5c1458d984e0c7c614458b8b16221c63c87f918ed162e63b83c718f11626660831119850fc6664800919950fae1e889f307e215fc19c89ce87a30fac2c4858707a116262bf89cc8b0f26d404189b68b0b2d9c12c8b6483fb2bcc0fe8af48aff271427489c68adb01e4038456b910a20943c186b9091515a6416882f0e72122a2b3c79d09221adc36e4565849e09cc11a456398be0e3c6304225838a08942a14561904a24c441643a787b60e9a2aec841110d156e12a83728a7b16d443f453b91060c7429bc049052114c639788848a5f1544142452d877a0f244484527910e0f1419983648a470e141c382828a3f02c4059827e8a3b0d241a3827e8a1f0efc1e588908a07220c18f829a89fb1c5c390828489f31a4c3c9872b107a1d2213bc2771105070e2a281c30a8113de3eb888689eb1e1c44241e783ce0a0a279c76b0ee20a12278c3b511ce0eba277c24d070a12be1be88cb06ed07b657981ed15e905ce2f685f3112503664408883095e0f8c24d829102e60364276c0a1050511ee39d847a89d71adc14044e5910a1ce435b878289c32214281873b0f05136e64f88451941135e321863d112513561ed83b2852b0a5444144c195562b020f4caf303d22bd225ec33b09770f6c1d644b987ba0eb225bc5830c4d12d61d688f30761129e1ed84a68603322c1808c8c8967234c10442fd98020bf460144b197ba2fb2170cc3105c230ca256ccab095912be44183e305290c2e1858cb4895b0c2c659431f863e220a254c4a90a8d12ae12d825f0db512a64808548894f0ca41d644a391060f6c14b44a189fa12fa24ec88307c60a5a098c3ef0261126e44083e302e9125e2e885d51125)) (q (ReplayFast.packedGroup 6 0x220c5e38bc90f1716a45d68b8f172d1e0e1858643095a1e0a3c0c66b0c0a0c9a026c04d00551a2e18f82908cc7221c41e868b09ed002e3c286630f162a443c4878100151e2e1e7800a8f131c3453e478798760d0461e4785948a04745234783997e0fc23c0c361015d1df628684e308b10ee61ed83b8823f144424f811e8eeb170c53f477384aa1db61ed83728ecf21fc01783c50236053a021c2d705a6030a016c043005a00aa3b1c7ef0fda0a123afc50d09c6152a3aec4e909ce0bb23adc31f0f620bca3acca2301de28823abc04b1105097e443868f0dca097c24a47538d1213da05ac0b50bc51d0e286851105011d06024873f805e00aa0d1c5470346150239ec887050a1ad4347825f0dc91b86428843505e51b7e26e86e0808300b4020802a8aaf138c25043c78ff20f1c44342478dbe091c36e45559102012c44083e702560cda042c52308f901ce04280728383155c2aa889281f7070407d473786e60dec1268729819e0a0a112c2250dc916ee1568282873721fc2e78577073623fc2dd472587762242390c5cf05091bfe15c828083bf020437f41c183be07042a14183954a060c553471d82460e1c23e471995e6191457a43ab8b862a4c2c2432789c6189a0c4c32703120eaa22ec0390922030a1b7c45d00720dba38bcb9717591c4655285e9154d0ea62bb865f0751011e06380c30132011c141470f98be1fbc630470d954a05f4553470b98020c1c601470986ee23841bd470798923152382c07b03e216aa381caa50bca2a9a380cacb15a51bfe08d81c88dfb102420141c5838a18c237dcaf30c922bd2279cc0109e6300a0e2c1c503821d3237cc11b06d508c631682310c4d078e3a881e30e91069e0d381a904fd1bde0cd819d04fd1bc660e87a7183d1b8e5aa869516ad0e0e1c186f08c7321442738323046218b2319c6330c71089647f86e281f708943a640f59446288407a80fb05051bd62b782808c7318e444945df97f23022039c0730bbd00f66048c14807700f401d46f38d4e161c1858643083212b422746f187022242377c22311211bb62cb859b05011bae5698ae68dd30f741d646e18c6e18b236cc4f7047216b236bc5810c6a18ba36ac23f046618ba369c693036f1b740db86e48da30f142784321878a0c82367c693108e1d22366c4910fee1b722aec3e307590d8e44386930afa0d8a20dc41b0ab91aee26886ba8d8b1b1432946cb885610d441246c98cae1b1e2cc865281ff21fc0a888c502a903f607f80fd1121168e2d185a105011b162cf859d0501047e244811e8d870cbc196827e8d83043c35fc1270bc11af626588470d771a4c35446b5910e16b42e8868f0af60a122f6c6890bd912fe26c84be8d670d04194833b110e16e641f8826846f0ccc2dc4235846e08d2358c25304690d1611d823486870d141a1827e8d5f21fc087814e8a17142c22c46ad8f8a1f1c14046ab9812302c17e8bf517be2f92354c7930e9119861e18329074d10961c1842506f911ae3cd83110cc211aa32ec0c9115a0312327c3c304d60eca320c43302520dca21bc43717ed18f65f08bf68c772f845f94623977e2f521ecc3d9175118865c98ba88b1f2e4c5d7445188a2163a30fcaf91619187657c8b1288cb11945714619959e2b8a2d2cacf15d1112e2258ac087eb0fd454e459395062a722c8c3f5152d16165418a96886f10dc3208be2886f0fcc31e8bd687e70fcc2c98bc087e70f642c88baa87b316141ec843707e62d722c2c58517290f662c683d90c762c8a2c6c58b0c462c3a2c5c5890c422bea2c4c4650c3e2b92232c4650c3a2b42232c44b0c322b0a225c43b0b4a2ab221dc3f508762a621fac42d07ea2a12038c28b016201dc0d4807087df17740c58464874b0fbc1d242bf87de0afa02ac3ef00a900f61f7803c883f112c20f4327864e19721d5c32714220eac2c58a28885b0c9c21685891425136e2c684da86030c0432746a78b1a193a352cc5b18d51a8e62e8c688d43316c634469f9886314234ecc43189d1a6e60c845a8d332ffc607469797fa303a348cbff18191a165fe8c0c8d072f745f74681976a2f2a33fcbb7179919f622a8b9e86d32c641b4467b96360da233ccaf1160919de5778b048ceb2bc4583466795922b6a005c00b1571198e0058ab68cbb284421643278cba0c9c4f5465d93ce27fa1f8ccb907e1113e65b83f0887332e465e4419996e32f2057c0af15410f3e0578a9e801702bc0058aa286c30f3c54340af8cba10642278439015e0d84528465d879e2a2a32ac3cf15110fc665d83f0861732b418544db993a136a327cc9b09b516c664c85b08c87325c2d8430198ea0c022c6cc730601161e63885868aff31bc2bf445b984a116a22bcc2308ad0b8661082e10b1a30aa170c2e1186919065e9863d977a164e5d385918b0a2e4222acb6308a911365b0844c887b2d7c21e458f96b610da2c2c3f30b1e16445ac858516d116462c88b768b1f163c5c2436996520da2217cb27085d1036592840c88a32c841ec43f38c7611442c98b1f07e62cba2c9c593167918ee585862395ee1886570861f959a187655f86199552169654a843b87ea2a02216ca2707550fd62c585a5087610b45248a2507e916965388a728b17283c2c4c9e713f50dbe4bd836e88bb25e41b743f188ba0fc42c48cc687e30fc4667445d88ba) (ReplayFast.packedGroup 6 0xf141d9406b85e601ac174478d97661e32237c72b08dd01e608d86f700f2072227fc4ff0cb2194a380c55b17e10fae58083eb0b4e1c02444c70b09e6000c291485b8c0e216c427882a8fc7105c0e445f1872e0e6414145cd954a17c455345cb87321f8a2ddcbb9177602ec2dd43df8b9a172c02883df052121f6442874305021ae42ed487b800a0a12364c85d0bfe1b223f1c3970fc5211603688448127015404948798eda0f6c401c0a506f9157e0a381570b2e15cc2c1855e893b220c22f849c8fd304ac3f4460190ba200a14bc883053622a414b45cf8c02180c1404595977213f45dd45778aee18d42e785948dc7220c1f3804f052102be37180af10ee2a6a057c0af156521de5528aa715262344548453197a214c45e7455f8d5a1bd22acc5590abe0a123e0c2ad110506660cc833f0f8117ae339866b0415174644385eb124a1742054c06d012e01940544875830e0f9c12a88f106e921ce5f48c6517f2315c60484570fe512ce259820a90e31bdc104463b89fe194a170c2e1180a301c2ad8bf10c7521be28f820890db02040e4486b8e562212434c1cd1162073a33cc72b0cf101fe03f828290cf2bcc0fb8af48ff7105422947f5841222f410747d3910e19e641e87948ceb19e433a8af315ea2bac46b8ade8f87221c41f84f6858f0b1c2e24795904e247c417471f88922174104469f822612aa34ecbb90e3e2eea33ec67d0d3d116e22d869e887b116c34e440d881a10f21e7c3cf15651b8e0578ab48d3f1f0c34f44558f863132226c44d0dc611545d04753889a2e723a0c44d1735036624d80d88d7f0d3c1a98752891b248424646638dee08322fec5c904fe08dc3fd459b8cc6221a090c5ff082504260848120823f166c08f40ab81561d02285c795110910762fe84cb0a150d161968253068909be20d841c846b09bc19e82348ac71ce43e9433398be31842b187f482230ccc160823b022116d619f86be87c30f8411185b48b2719542c944f5910a1e5c28084f490cb11244154863908620aa430c33d067e09fa42ac5ff104d214e2d18652909b1ab44144457982a115a424c04b005520ce34986cc894b19f434e42b1856220cc448444b8876112c260870d1521014602884a51101019603280690395211603d83248f9b3014170c7cd18260b823f3c7e718c11c863c98472812f025404d81ca80db01b404b81ca8ba7174c3904841830208aa41dc021003e03d241bcbf9007b00f422b4833977220cc5dd42b197762ee41588882856b0ac415a889090670ad444142e785ce2fc2275c6b909d520c631689170c550e0e1c180f301f2148a411c821104617ba071c0e305051d4e291806f839201bc0e646f395be169c5738afc8b6721fc24885b286f70f741bc88e306f514264fc86f283d707ac44241ed910a14243a941eb8bce24342ec41e783da07ac44841e583ca079a403c40b08052016443857909ed200e44285130ffd1c961e0872487d72c0c1f58adf15cd200644287930e561e5427282808fff221439a87b10b891ff6441829711be0a523fdc24f05820d123c8c8850e561e42358c33d0d611fe613f851f00551c6638c86fb05091fd61ca889080b3016402e80c08fe71f0c625448d910a13942f186b909191fc604084f88c9f0f8c32747e987ba0dca1bdc3dd06f51f9628d851905011aa604080830d510bbe08e849485db0bbc46f82ec8483090414147dd8fba221a24dc883110201141f1829500be126a3ecc87f079a1f623f1c76300060a0a3efc4f50a051f762f589130b591f6e001830305051f6601b814e8faf049c1b947d5822607223e9c7c50bd91f4608781c88ea71e742f145ed8d6e17b20c8c2b3112106360c681910199097644382810d5a1d4a075c0eb0455048609085e083271b940db825d0509062e5528aa70316064c141452f8a9e14ba053c14f014e05422a4c5451212152205cc1c90172072a3e7c12d06ed03b607580ed1121042e08587878242178211ac2c104a608d23c2c10105051b2633686c880a3014444147598892111c41346f3831210b43ac8a0c8de31e7c18f85e68d370b7414246158c2a1bca26dc61509b519f6378869a8aff18542bf42e18de20b8232ac7850ca911463718450887b1b8c21e444d8dc611321fac6e30cf90f3e3c283ce86c31e141b0436f86de1e141fa40af8f0a02ba1ecc36f0f0a1b8c1ec44658f0a0dbc23245898f0a0dbc2c443f386de1e1437183f317a916461b787850b2116363c2836f0b19162e1b787850b162c32225c78506de112a21dc78506de10ea216c78506de10b20c4c78506de0622333c00b0ccd10de3c286e306de10da353c6150d4d0c0630a83008b0f18542c3469f8f0e1a7a34ec7870d39115e378845688b71bc460d845a8f9b1e1c61f47c38f0e31023e0c1290bc1015e0a7805702a51efe14087310d0e1d223a6c31f0f62220c12a82e88e971d2c491874c8e631cc439982808f7b0f8c1d640c38062030a3ddcaf303f62bd2365c6070d951ee6511855314411ed608e857d039d1ece07980f10a591ebe440866d0b991eb622484f48cc71ab433182808f53086c10745b38cbe16ca3d1cc5f0ec6318210ec21d015a08323d0c36f0f0a10ec260844b0b862a4a3cdc3cd0f330ebc47a83b085470a8415188908f2b1ae43c8c7930bc5077e20b81de8f1f086c108478d974a))) (q (q (ReplayFast.packedGroup 6 0x1a7e215869e86731eac19c493b808a0a943fe49398e562212498cafd113507de322887b03ed24be2a980ca92472fd45cc892291a72f1c341446588a211942d3808c8d371a4c469415182a221fa003c69b000e0ac2496c6930db91b9e34986e692571bec3dd83ee8f1b16ec15d8594829f21fc1e2811b029d16363c6858c8e0b16ec38282b092531ab433c49278dee21ba492c6f70fe9248e5d6878492431ab43ca40038e32000c47043f189ba18c2185c30b07e1018603082ec8ea3078c0c987508deb1d4c5d842dd85ba16522d1c5a30de908e61e383cd078a16b427b823903251d2600388928b1313f436d444f974a220c5cc8589175a2e3c2d489088833106422744c989921d222acca230ab22882483c1890b0923565e388d89193288c07e8a2089ff17d427f41018202092417548c38a321f942d1860e8de72b2c56985a50de5229e5fd8c08831f2a940c78aa68b13163c3bb8ba50c4111465658589011a230c228474f8f26229c483874e88f32bcc57a81fd1191117e22f847887df0fbc55248a198be172c630469f8026003c4504079802a003403c455f82c618242af467b865e066c34f444d8cf6113244cc89908990fd633d83f4887322641fa430b861610e220cc30b08311a0e46a8682923b23545f548d991aa2fa21e7c3cf11b102be05788d891372c5c44d48d79562235a071c7b101c51b2628986c892070d0422483b489971cb42654643898e190a462c0510ce6034c2a24109867e04221a2c2c10689162e04d88c4800b288c510800501e911462c58450873f0e7c62f46538bea194a46dcafd0c3900f65fd803c89f704740e444df89be13ea260c4c10b49177630c85dd09811dde5e288da893312642a5477181360baa3adc75b0bb51dae5118a21120603d207dc0fb0eee070a3a5c68d0ed6229a268c4d10ee21d2a20ec4e308390b7616e85ba8c3f187c228484781fe246c4238886800b00142ac491b81fe055408e84f688ab115462b461f9166187a48cc51f04111bce37981e915f90c166008c0305ff0bfc1828890922f03dc1c14913962a226a488cc5f0be23182486caaf11ad242e043830705d50fbe1f78aa68997132c2fc49099786236a0a8c03702a1241603d81c692070b742ac49018b0a130247fc06901360bb247ec7930bdd23ee01c80370db917e62fc877c84cf0a7c13346058c0a155a1cfc39f18c123e62608ad49167130430c469b97722eec34e871b112516c66008c030e161a6a256c5b10959188e459862291ef2e645d6469b8ee21a6a468cbf50f0b2f0c46d8be4855b2ee41568bba8f07238400287188bbb2a94553818b05761772379cad515be1bcc57388d08d572fd43e6440d9622103234cc4c115aa2b9a179c2f300d61e122c6c8d517d61a0c5fc86990d56129422b86a10fe6315c63285870f05014e028805287431634228439f873e0e8414148f58d2620f40f148f398be22fc63042c985921ac2478c8410b6d00ae018802a87b30f641f9862311df16a45c748d391a6221a0e2c637038923ae31086228bef17dc2fc82808adf160c2b748e9842e083a3baca91110216443ba46cf89a61b3a472c1970f51238e3858283060730041818c028eeb13043ba83688fb73004601870b0fb613ca2abc4c90aad17762ee85e505090666087819891c32bcc0fb8af491bf043c2f048dd85760a1245cc215041d190e2fc85568a63085c105444b8c8612b21f4c7b10bb50da645c83e9089507ee29881fb06d11e8645c83e90f41188e29886228d0714c434144b18a6212c21b7c3e906dd0f661f488b907b111961f488b908c916261f488b90b1116461f485908b1b0fa445c858c8b170fa445c858a88770fa421d418987d20622260c8b90981199e45c8666801722e40058ac915b910de29888b907d22c7421b430b83f60c2a256c1fb0959236e2988bd891b322e456348d791722b1246ac53117b51b3e3d286ce91a7046c204836487e722e429883e9174a0fca3c1c1fb06021e0a461c1e915bd22fe2f882bb0ec51456442885d1186220c1038515117d234657f8acb0c31232e2f883748fd310cc3f447c38aea1f0a464c1f31121187630e840c90ab20fc42a48c7863e1ec417547e382261f8a462c10101a20a0a004c31b0011230e19f833d0a3d230606780bd02a922fe3c88277097522f634988a691771cac43141fb994e10d465441f783f607dc14148b99576068455e48b7879a0eba02dc05b050522d63f98c5691671884046c61f08a101c604682c500e122c617888b705e522be1e383b08a1309dc2ae8882885b0fa42168508915b1d045d846f9910e0f1437c47b9888e2292216c7b9085922a619884470da1229e3c98750823f1ae408f48a5879a0ec2451c88304920c6c14d48a1868609543eb489f833e082244ec87f005e053a34dc3030ed61a6a120c24105ee0a0c2918266811f023c1744897881a2bf4588487388020fec1044615858209fa174c2e911d60baa217c8971049103658e840c86d32c7433a8aed06d22c041fa8b150d0210bc25887410d0a2ec42528bc70d422f6c439861488a32c74228489b963a10ba33dcb1d0cf5226658e836887b32c741ec43f3963a0fca44bc91d105d1a6e34d8282912b09542b280a506e5223e0cf87f48cbb00cc32e460f8b06183a071c31f0eb601ac07146018c022212446c3291117) (ReplayFast.packedGroup 6 0x155a0bec17d0bd221fa0e1c4cf0385101e4418ba50b761a021a6c5ad122a17521a5c34b069a07220bdc40708cd0436086878682eb22040bd817489bf07dc31741c38a9e1d8426f41bb838615140dd82848adf1bb42b74955863a2832231c3c308c513561a084d492a70f4c1c087aa80b721fc00c801d0066016c32e4781861e1e024a8c3db06761592233c42b08cd054e0a9887e929f09dc1d983db11052536093847c8913122418a494b8b9215724a4c5c9075900c605980311091237638888dd01fd110e17c84028853110c21449478b5a0f1c1d849458ce619a410549438d5a21524a0c3c709e1230e28d85190d5a230c39c8854927b0b0c41346498d5a20fc324493b8a262212499c3c5031524a6395816a8dc7220c18e82550dc5246e3c9892c810b0ca404247a583421e9248bc6f704211e961ff88248c4f04b409586268dcf1e9424887f70dcd1ef613a87bc92030f7419d83b48d371a5434d47a1807621fa26cc33f0759130e26184d908b1190612a86408e4710b439143698f420da443f48e782ee05c42ac48cf8a021ec4254472f89d622121e7c3cf154a02bc1b08a7f14fa233c55342cd910a1cbc16643318662221205dc0bb1105233649e88848d970f1436548c9910a21743c8429f853e220a157c2af110522e61ee888c915724ec44144ff8cd613fa324c82d1266209a24dc73b093507de32481f6815709d4055488b835622e2436c01d003203fa357c023003e03fa0a9c0370d5d015e1b5805702a500fe14d803f0521200e1e183b28ff7209c1a084ba8fd3209c3bac34109711c8e3ba87228fbf24dc41243af84ee0eba1afc88304ee0f8c1d6423b910e105c443823b06bd1eae1be88cd06f11e061e587fa8e5317fc41f882c80af015c3944175808a05d21c1c383122e03c429145b390fe15c42d9454d8dee083a077c54101de15320a8c87f079a05423b7c31f0b891da641f88288e9320f4329417984fe012c0bc429991060c7c28188ab05310ebe1e383ae8e472a44440887f14fa170c480471590060dca389c40b033e21b224dc60b0ef90b96172849a86270c4c14145a384aa21e20c9c793110e20f43fb88bd11ea064a276c7bb01fd126e24d82f680bf017c27645758e5613d22a4c3e31115149e2ff82810d5a15d42d143a1878e0eca1afc8870236149a07ec0fd01da1522079c3a10e260d7a03ec07d061203cc06042fb8a3e0bea1f5cad315da0faa382c05107391bce223886484a7094c19e87e88d970f1c24146bd8e562212329c85d0e56209a323c87f02f600cc48d42ff8ed20bfc3b787488c670f5c1df83b08c3b12fc1424605867a12e22c6c0751241133644383290a461be2242c3dd0909062e19483dd0769060e441829311ce0a620bfc72d0d7903fe5528aa7031621fc2e18881030605fa053c6071049016e07f80a700b512360ce8208883b0684104421d832e08721d5c86700090e86319871506bd0ace2898652807700ec13b872305661e4218ac7f712590ace2898884807700ec15986570e4624e4329841d0b3a2002189c52304960df2159c51311090abe18e839c82d720f4323403b855e0ca4391816b0b3a221428982af0c9e2004145872b0b8a0c7c3c9848d07c60ecc1e083bb111612d412a839d084a1f7c3718051008a012c335860509c61d7c22282070cf6133407e85fd018e03240828313007200ea0b5c2af06520f8c39182af062a221439585130e3a171c15985c5063e09543718a0d0d1601145d287b117e2140c56f8acb13f210b432a80af15ae2bac3338675084a124c6298c11192a142c2ae8c6d0c9e0ecc4458441040a11145c783bb14fa232438282a90d7e0eac3d08b0106f60df4379861907ea04b40b5815b086a1b2c44d861d0d021e045498aa50d5a1d045cb83a1188e16320b9c7ab02e5248608d81c8855311e415481908c8f1ab441343318f2613ac2f74315855e0cc4323403b80760c520fcc67303f1194e33586528c8f111c2ae444f809609fa159c66b0c0e0aca157c887089e1c8c15783410cf22212157c8850e56144c157872307c60ecc12a88850f260a1c3ef444f888e191a14fc29f089d191e19d8646900b12c4342464787c60eb2318c64705090abe4438921107a1c8c4a082af0682209c44287930a261232157c941110e248441e88050fee1a4c39183e3110a1e4c18c86a90a26171c12a82af1252181c335841d09c612fc41582050f5a10d4345877306fa0144022812d0ebe18c40d881f7117e0bbc0e749418e562212490c44710090abe027831d052106465798af503fa23840f982af032120164438723110a20142ae83410cf1201619d855c8e47217444246ef842e1bba227c24905350ab644287230f6224f205dc909089e0ab405d88e1011907ee5d281fa83271a4c41e892d03261224356880490671e94419465b8fee15f424140a983ca02a4141463b907a2482159c65b0c750a7602282b3053915ce44387f70ae61f1c241417f82fe0a0a14ac045052903e607c8282871f0e541c7889090c717fc43143198d720c6244ac0bd038d17062758192866f0f1c1d941f9825a170419b41f583f207d414147e7885622522c3cc6d0b0d1b363f38c5e847f13ac36640a980f602a2119c233047e18a22c6c44f0b1910a62148008927f01440278540927b1e4c27585da8757164c48683ab11ad)) (q (ReplayFast.packedGroup 6 0x2bd43228af2916f008c010820c830b05940b4859482ef05dc0c285949137006400d820c90f722140bf872b0a1624a23f5c87b01fd070662f8c610d9a1e8c3f581c087e318dc1f848958d5e001242fc75d03451b16289876e8d6b1d8c35a45478382151a0edc87f14fa1c440ed426d910a1e7442e826d09ca1b123e8c62117c91eae54d89748f4f24243a947458dea19020d3cb97034d130647c84c0834f1d040d3457f84e222da256c4ad18da15fa394c72910561cec35647338a92220a358c76704fd198e60884568c8323543c5889a83d307a444b46198ab62fc45fa45d387ba0212064c3250192174c01c892c8a6f220c1ed85368bb309dc18f85d88c2b1e9c56583ea8bc70f8c1d645bb972e18622c7c721110913262f18277097a220a178c2eb11da0bc2239c8850a021ffa233cb990b1d1186230846686ff049c1bbc2c50c290d961a083dd06d90b9e068889485c718b441883650c550b2662f87eb18c1092e1ed83b2841b16ec44141fb885a22ac53f408f84aa10cc18e808e83cf170c0edc9071165074e548891c83a314cc45941a7913604965d28bac812b1d145ef4031806209fa044c7330991017e092837e806b221404a825506521eac044852307b61cac01f84330fa22a4418e8a0d123a16941ed832904aa254c212831706360c7c44281d10f262f7c608809506ee02242dd824b01fe1eac291800b0c82124c6298c6d10060ecc5c783c507820d441aa8a7d03ce0854623890711f2069c16486b1192a0b8c1738c01006a145428b8b090f5a07ea01ac25506521eac04a83db063e0ecc219824b0112148c4a98425062e0c6c39283c1042a0e0c3b981db03a608ac01a805e834f0c7c28f802d034e076e442871f0422144c2e241d1812a095419487ab0112148c1ed8641022201c428f802d0bf902561ed83290c821724058843306521dcc0ee888504e609d413b872b012a1e4c2f7885f0cc5026e48988ac812b221442e85130e410226442808908661f44440825506521eac0e88793110a144c19483db0e56217423985c50766231c1e2834f06a6025404d887f0d92071a0e8c433041a095419487ab06a60d3c3b981d703b601ec0e8497f84ea12f2106c43306520f6c3b983b304e609d4442872b076609dc320851f0f2617bc42f81a703ba0832401c32907b609ac40145e7863e179a150c8830542235e18b829a8c1f0a7c14145a18b42183a216c42d121a235c43b80e492fb2a4c483497b811a03fc45949798982225c206897783d2259a4bac90d0f1206224b9c8b30f1215c24b8c33d04a21db23d5c3db0f5525be44185c90dc525b63c986d28a6f095418e853692d7244c48a45379106172429b827e8dcb1a4c3c986e492cf2b7c45941898312243446b8877120d247643a8a9b11ae22ac53f89068a57199c29548d98b26165c33a87a712cd141e283888486df21d41b7489b979223623a9cbc912391a0e5e486828cff1d4c33f47418ea62eca32ac7410cfd18663a08bb28bef2bfc44d440d95fe10321e7c3cf15ad16961e78ad880170f3c00540af815e2b5a2cbc0af15b1164e057800a86d30da42d2457186d218622abc36915a910b6216859289c310b432a41898312164a23ac85d08e911c62fb8570866b165c238410d866a0432261c50d098509b6270888482f70b0c0bd403184da00c2070c0510ce603842a2454b8e66155a06fc67309d2037c2a5423d849208f23d2c3410f4925a642f82668a5719d4295496792262262295c52b113121d60c486548fa304ac43a47a795be169c3b0424b8652092a3d0c72b1109041e09381068ba71e9c063436583f22202190c3210f41036e04087d080af015c06d8364891f008400c81e500f6065c2d5447586820cec33c439b90fe174c2cc865707360a1424784750a7a04741e3836487870f1c1e186e48bcb317c63087ed072e2a94553886d0a6623cc43f85e50e1a22024b2c6d90ea11e1e21a842b1051094e129878692c7217442f88e48ae30a042b8856e8eef111c1d6440b8816100e223833b080518863bb8ba50c412586046878390da17343c1495f8cde160c19145578c16155a061c081061a030a4aec33b088e153a4adc2370da10dde092838706ed153e0cf854e92b321843b949578832112418544718b0611c22a7c2c30a9d24565d288830cfe1a04477874091bb06740cd851f116309fc2e4802f109112e61a084b8849f220c18e804f049e0f8c13982909157220454885c3100d14ae1f5891288b314ac22c44e18f3a1382261c73b09851c8e391861890a709ac45547c385ae0b540e442f385e60df2378c7c3110d092e12583850f5507ae18f88850de207ac063467f8cfe2e945d845078f3a141c42e84e509c2214a2c2c3e3129103962168584810f039c04380e4869b1a241a64807953624321a6c34d110d1b1e33486c6847b008c00e823c8fe306ac3d4443f91220e3c21f479781061fc210ac215043e224232ec1a10c0e083a2ebc599111a21fa0cac1950bae21fa07bc0cd05ee03dc32e4787833209fa34fc3e70d3d1d865758b008e5b00fc17945778b0215da376c287171d0bbe17788868bd30c5c17a88b08a67173446e44d38f2e134c29944c7898e126a02fc05f0ff9099e1f1826b114908f617b823d04cd15d62ba88848bab0c6c448454f8856201a177c11d05de24dc2ea44cf8e5a) (q (ReplayFast.packedGroup 6 0x177c1c8830312450d661e78358860b0c142ef41e9898207a44b3840c8c7f22dc44d88e08aa3115c2ef83910606199224cc4670fa110a631887010c7d0f962a88498843f0f9410f84288ccb119c3e88bf4892b130424a46598bba115a0b1c18502ee058a17dc4e105f607ea32bc1d310ea1eaa2c3cc670b0d0c0663283008c9731942c3464397321d02190cc6d0641136e63684da8743234c1d0463f8d060e82258c4b1074118de46986848c6b1a0c34246318d061a42310c6210ea518b63108be68c5724245f343d987b2220a2cfc59f110d189e4b98722875317ec31a83a88c4717ec3b4424d908617ec12641a983521e3a100c20103f5184613583cd0f3613543ac45d3803e006c09185d28bfb0cfc093819b11bd17de1ee832906d917d641f86ad08d117ce22481f488e317b423845dd97e20bf42ef45d78342067c10287fa8b3f1a4c41e894685630ac4412459d8e6a214422487df05c5110e1ed85d682cb22840b2844282c72ee45dd869d02c6135c31888928b27218437445678fee1a242b342b1926e20aa0fac3290da101fe45b889b056207d420788690396045403f4585916e07d22bfc255007d108e082838e840f081c5734129886609d42e4812912b1101612a83e706e9100e2ad87cc836f0f8c4a34187836e061a1eac4050846100a10ac3d507760eca109c215042515ee2498c4489d313a4314456f897a220a2abca7d10fe2e3c1ec88eb0d5e1c443c64451959629f456f857110fe258422841f5913607d415841138226066c2f045358652193a172cacb14fa10b4569887f05ca10ec29a41798dde05e229ac8970f762b2c4bc88970df60a72282c78d0c4512ae1f1854888272fd444d878486af2bcc57a85350e32192c1ab43ef8956115a092c3db111902ee4408acb09c202bc0fd83eb15be2b4c573887f152229fc07283ef174a22b42098b97175a02ec0924481910a051c0a28505090115262e484b48a8f02dc2fe45278c12257a27fc8d50c8222dc44d88e1112d0c0e565870b0606141c4bd4413959607ec5698a91110221fc53f80e5082502ee05d84ff1211141e32288670fb513fe45b81770bb9125649889770bed0fbe49887bb126217dc37d83ef1165110e56585e50f4622cc37d808c88272b7c5738897125625e20fdc4e103f507e60fc828286c71ce420942e38e6a2144432424d90a21c9c415424185f2255a0fcc24d048105461f3867b0c2209fc316862b009607e201bc33b088e142402d836310fe1fc42fd88430f4200dc215890112660f741e38887110a1a4c3c981b711f6208c2f78647030e211c40b82bb09ba18dc39b815b05c500de43f803702a2083c0b0836c87db09d4424400987da00221b1c42b110a220c34f84470676254448085850dd21ef400a82cb04ee1e4c2218823069e0d8a004c22300110bee24a842c835f13742a341ad8cca19c4449416d8e86171201bc1af035a111c2bf82710f7200dc1a387f902da0bea261c039018112ae2d885de80b7180402d422581e6089224ac789100d112e5fa81850f0908060c48789040110463f986a287af2fec60543a197f21a5a1c8cbf918150dbe2c986768017002c33b43698cce19da1afc5930ce90d660058674864332543534301992a0c0217ccc95089509ee35a888684d310d4465416384f609a438d863f09ae13f20abc15702c615ba136c44104d900b613a802c85cb081c1b442c98c06130a159c7451105081e216855684030dbc48641878db21cf20bac4b10d2104861a083ac80b7221402d833b0bfe21741a0846e820f0f1c1da405b80b60d7c49d88c881ef1cac367405b80b6171c441405b87ba0b24223883f0bfe2214100844900b603dc32b857d020e144c159887b0fd6167c145873b0e52171421a831f110609543b9887905d2049c2e4829105ca012c0c341078cae17fc46186c681ef111c2ff82c9089221fc49d887b07ba20fc442820708821114100805b11060954335812104ee1ae437183a10e5210d43b98879095e04b409383f1020e05d439d86c50c8603da0bac5ff107e1ae439484350d6e19ac356852712861ad40ba877905ee217a090c93b1191041e16082c51161016e02d8883064209dc49d88c880b7016c1648449088e21ac4428855024217fc3e387e510f5016e02d887f0076220a02dc05b126501ce1dd83d70769016e1648205088e11241ee8359107e221410085f511060954335805b08920814100866b110a144c44185f50cb213fc08383dd0e3a14541e28073129e0be40ba410790fe1674083405b87220f7438e8515078a01cc0ba86c900b50e4643f86570566167c2ce872908f610d44a184af05160d542e483b286b30cbc1ac84aa84db0f04208830f08a5041e44281070d7213ac23d8642820f195c2ff866b04d9021e18e804f010d01ce08383dd022222c416285f300e613a41898085086a189a17cc6690a0d05ee17c817a85932214164803b11050b2643f893b10ba1cac44388830e4215220e0c6cd05920e440e0437f8af61b5424a42f385060934179418784aa10d4370837f030d03de12a86b3105610d4370887901ed07460e8808c8733317c630870f0732001230fcadf0c3d1fae44387f70b3a167c12e429d8e2217343f540f784aa0f9c07b829d05ed049609287528acb1dac21d432f865e2532195c32b0ac923b6435893c8c8b) (ReplayFast.packedGroup 6 0x201444183db174a221c249832918a6311c0c9805b06561f9c1c485770f1906d629784d283530ca4440887f034623520c9cc47110e124c252841117e22c2445a805b0c96136c4ab84ad18c61c1c3e68bf50f0a1c5c44b8073111e28320c5c3890aee222207bc4490352220c0c98bf105fa221c2498c53110a0ca45c780371522169c56f800b14fa0d84440887f0b86201c2cb861507ea217458489130caa17ec6238c1104aa062c0568a0d034601cc5d28897115a1c5c31b87a701ed062e12a88870222064c5f882fd0926314c4428329171e00dc54885a715be002c53e8361110221fc2e188070b2e18541fa885d1612244c32a85fb188e30445d288ad036a01cc0c58a0c836b225c38b863500b6115c2ee81a30f4d06a619d854e83470f6c33781a30b2a1e3436f843510f1068e36b8577086a0e241be4193806e220443f888510b2215c49a817b910a132c42885fb110a1e4c29387b109ce13ac43e817b1061062e05b853703361c7a0bdc687044905365f882fd0d55050e0ec81d70ed9045e088897f02f503de32c805a80e7074c548888110fe29f42e189070d31018622b830080b712941204037806e17ec42188850e56220c308887f00b600dc29a888280b7016c224832f1109016e03083dd006e016c1b285f706da0dc419e886f0372196c3ec4061806e221c194864f110500de03088850e5617ec421807308921d6401b817f0f8e0cc201bc0370bf6018442188850e5601cc379884b109e10d41718bf108921acc3ac8441088a0f743c98bdf00b62c244438c470ba613bc07a888304aa10942f78277117221fc23580070bf62214441803515be2e942498c530e561acc1ee879318222e3c2d384cb0bde0cc413b822d066e22e437185b314fa28344fc83610312081c2cb88d90c2a225c3408913034e050a039c8850352053401b806109f2184c421872b117a03dc349879700b6132c1ee87930bf604ac3fb846b0cf60ca40c583190a1201cc1ad83c10d5a24a40d183c301920c543c387e110b214c4105820904c6117411181b505fe045c21f414d83521a4c44284cb07ba21fc49985fd032619940a680b1016621840d1414d87ba0184349887f00b6132c499819309f2184c421872b117a1aec47287930bf617ac2468209029a21840dc83410d9622720d4c3dd110e19ec19481a300b612344a48882834702c44a48882832709dc27588af09721bc20a6c69310860ed408382390ea2204c1bf412b8e5615cc27581928117229c30c83d680ef221428b83e880c3221402d8061011601dc10d846d0166094a045c87f029a018444187f70afa00dc41f85fb0256086c1ee808b00e210cc01a85c704aa2564094840506820a24059804b005a155423485d1066a0974345866f0c4a22fc28681a2829b221c0308035110501de05881a880c3220c16c81db006e01dc443883f04aa17ec1ee805b00c205341a0833f067a11a428f872b0f26132c34982670eb206dc457820b0de2191c33984eb030e0aec1f8812d04d105360ed8077110e00dc2fd85e308921cac265846f0f8e0cc2030c2d9006e01dc44381db05ae20fc2fd805b00c21124197406187ba1ba43cc84b909b218cc30283cb029a11a428f8919109210d4298886106ee0024066806085b301dc43f82d908920cbe395857309960cc216cc077110e21fc2be81db090a1ba41a0848285af17ec39a86030b3a0d0437441db83b617242fe81db0b920ae4135827700ee21fc443857d0fee1e4c26584890b35076e0ed82770cc90b1644387f70abe047c12e41db8162016c224848c82a3283453e890703b6188a03bc32f07ba0954194811104da00dc2fd82c5096a0ecc45c8449088a0f1c03b886b099622ec16b82d3066210d415c822d06fa147c2d98383018d01de01b811100ee0f7416284b5117209b4194871d04aa10941d983bb02a20f1c2228449065e17ec39584cb11760cc421a82b9044e08b4277837d0e5a147c13f8383062e010442487250dde0a0c01c88ff11e105462fd885109ce054417142c580ee19ec2e4407780b619d445c83dd06520ecc1dd83c7096a1124162807701620a2c1978255084a1c7413680370bf60b6433a83dd096a112401b824c85b31cac45d8331086a08b4277837d0e5a16cc18b86ef008e084416c80608ceb09dc02d866501621124246432f865e00dc2fd846f0652044422487bd0ded0cbe01b85fb065e1124237432f87ba0954194842504da00dc02d820f076a01cc10b82230dde033418b832f0bf60b14370884308d10cbe2a4832f06a616d2332c72b11f9189e35b87428c47283445988950c4d022e04588848af720fc2be811f0fee11ec2bd825c8c072144311408b8116180c056822100b6082a045c0ad0442016c10585fb10861cac379803710861cac2248795068210d4441877304aa0c7409382e9011625ba301c037089209322dcc08d0cc90c0e5ef830284cf19e42248266848322d420882408aa3069c25884a50d420c8420c82f90c96154445a457b8c0616e20e8c8b702ee18fc0e843018f9a15ea0a1c4b10e2e12943c286a117ea0c841eb84570286255a120c64b060209022bdc4550d4a0c842bd830a8ce3192c17c458788aa1a9419084190af70be4109c64b0b0e15ec38341438cce0be20a0c8970f0607a209fc13f0286050444585150425199e45a864a8607))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1412a812d038a05ac13b83b308860f7c1e28355069e0d4443f839b08d6050c24b416b910a03cc33241438d1a1d943a740b7910602dc005803711021b2444240b7915221fa005c07301e6221405b872b0016221c0bf81430d6e1ae42e7816a828703cc442872b0f2617ba005c00b006a220a05bc00b110a01cc3c980f3016e221c0bf86930e56111c19d84b30a2e02d440083af030d02de00580351105002e005814301e602dc443413f836a06140c9400b80e6050c07988850bf61cac4218795068204fc45d84351106094c1c4825510f22e946298b8f161200dc54885a715be002c21c8bf10f262f7c6088881031622140a1872b01e6210c3ca8341078a253c332418b90fe29f42e1818b0aee0d84403878d0b4a18543408913100a22b40d485df08ae039447a87cb0f8e075a0b6cbdf034e1c5c5ef85df0722112c2794143910a1cac223879301e6132428b889e827f03cc126888307b60cec223813f04ee0eb209fc88501e6199207ec90703d1015e44383c50236015c37c407380e6180444280f301fa01cc3ff8517096604fc01a8882827f03cc0398447110a1ffc28685110e6a221c32486ad0b9e10bc3aa85ec81fb00dc4408073110a1cd407987ff0a4e143419840cd84ee15ba047c8850f6205b2039c88300e603cc44281ab00e204a409f8035110e20fc01b88810bf60d8c04787c70e56209a047c08f0cde01c4094813f08661d0c0d183db04aa01c40948433068213543b98143075a21e41df83cb03ba078422282e9063e1dbc163847b05da109c24f82f7031a033407e822a8347209c476882d08f61894144849f12b2068c2a041ab806e01cc03880f3110a220443f81ab07b604a419d8776835700d4443857d023e20fc12a84330abe0b142bd847b0a1a0d043b7877303c20ba209fc1ab05860cec223821f07aa076c1dc83bf027e143a0d1c1e10e9903964438c470926016a039c95d01e601cc44380b7910a199439584cb0d7218ea039c07301e622141e28329129e1992039c037110a220443f86c9036e111c01b80f300e6220410d887e80e72e3c01b8b09036e111c0798887188e2a442d38adf001629f41b0888110fe170c40385a50c2a0fd44898655110a047c0d1889700e61a6450680e5016e220c4fc81110f3a131c280853709ca1bfa0dbc0371102221443f86c912ba00dc440887f036e03cc10dc5fb110a0d8c2af811f09960a020dbcb8f006e2a442d38adf001629f41b0888110fe170c40385a50c2a0fd458489130caa221c623895d043601cc506888307b606dc3fa421b912e068e194849318a617ec60885bb11062e9412a87170346064a079c0f30892221442e84b3016202cc10d41f5915a08920edc2550bd1061e3e386f0822f11240d0864d041103ce079888281ef12942ef845700b6161c2f287cd116616e2079c88501e6217419e8449067e24641ed818701ee22bc13a86f681ef221416480371102045c43f844901ee0cf419f851f128a17ec1f8858304aa20fc49a83410f0e0f6c09683750576217448c81f50dee0a2401682810be20d320c3c885022e21fc22480f701e60d040fa83db030e09dc45781da830f221442e811710fe03dc079833d08920cfc48c8341110a07d41ed883f030e09d437b4187915e061a0edc6930996076a0c3c7930d26061a079c88501ee095408b887f089207d41ed85fb107e24d401b888112820eb413b825901ee204c224811710fe22141ed83ad04e609d413b8941006e21742fd885910ae220433786f71232237c096862f01e61b9212cc66f0f0e0df41b9812d07e225b413d42258e2e064a0edc6f109d5045e08b80f70892221442e81db022e00d444141db844a220c03883db025213640ed8861016612ca0edc3db1291045e01b8117110a03dc41f8935110215f412c8037107e17ec4408577110a0ca43e4878703b509662c0866f058a121c0de85f884a70f6c1e841db910205a40b885770ec6160408f866f090e138c238825906fa0f6c4414117910a03dc0ed8117044908e61ed8948844b05fc0954117822e01c4442885d089212cc059821b90c2220c103c1290975076e08b80351105045e08b8885006e220407b857d107e081c07b8885006e220419481da822f00dc442888101ee157c41f89350fee045c0eb420785920b120edc55f0bf620fc3fb857d023e19bc164828107e21b7c35685630d1210d412c87e107121f3a0ebc17f117a1e4c34985c0822f03dc0eb80371102221407b8449022e17ec08f888306520f6c12a84f106aa0df423e8435025a06e42fa41d987b6095414b41d7806e220441f857d110a132c16241178892045c44141b98cde0c9a0dbc19d0336152207bc88701ee00d444141b588522fc40c9805b11360fba0bdc03f062503de224888701ee05ec441419397e21e9c1d0805b08ae17741c88bdf11a105ee19486d081ef00dc442888110fe24d442b885902f6221442e893501ee11245f888870926314c5c780371522169c56f800b14fa0d84440887f0b86201c2cb861507ea2c2448986550bf6210c5ef8c47182222144418ba504aa22b40d484b103263004385874b09a20b740c5895100b6115c1c88bf50f0a1c5c44b869901ca27e428083a90922197c0da419397e220dc5c780371522169c56f800b14fa0d84440887f0b86201c2cb861507ea2c24489865517e2) (ReplayFast.packedGroup 6 0x220c4428067086a2144224827310ba002c13a86f700c6094c1358b8f15962c246088255004e2fc462984930be600d41c2887f14fa2b7c1b08029087201a4441827504e61bdc04087e30b92147c246406997be01a40f58a9111561fd427881550dd628341aa8913016e241c6238915081a1542034c88304e6172428f848c808f221c3cb89410432011c00586f7110a220c12a82091232145c087806901b5011e43f88850432221c441825509061a4c419811d0fba07243e1839700d20b7c28b8046812306244408a910b8603f2034c8850f261f0c16d875a80cf09dc332888480cb19944424063867e21ba030c00b0246101405e80d1039d014e482802380d21dc200ec43510a20074442800b1596220c1a085a301ea094c1ed881910262e940138023063a0c6c18b876f0d8a283460885110a1a140458488750d5a27e4057888704020e041f5852b1226245402a83b304ee1992011c43510a2204c00e88830682168c129888500160f6c12a866504ee00fc1d9828300f6014c0118353038e01a42c582ea8047014c0058acb003a220c1ed885104aa10d44428813004e0d0440c880b0ee6168c12980230cca09dc01f88e105360ecc396828300c601940cb8adf06d22f7c03d86ed078e1ae41218c1101ea2e945f88c53123e221c62287c70c7622f434985d70e86133c4858307161217144fc8a0d118e10e4270820100d202bc1f586eb038e244c44b82ef122a22b438b82b30fde1e340304055910e200c5c7800b159621d405780f504020fac48988ad006a2b7c2498c4718a60f041e2847914fa0b942b88717011a06ac09f4053886a2144013834110262064405801d110a220c3b985a304a6008c1ed82550cca09dc14d803f07661cb4141806300ca014c1ed83b300160034007801100960b341d682d1059e04e4098841f025e065c01a80a9026e09ba029c07b026a1ae4121891f026e04ec1a781b304de221c21087c70c7622f402a83a50e86133c485830700a60e8c2e288c707c2056c0b387e900ce08ac1018423018d0196005801d086a220c1a085a3050601ec15d8287078e094c09a88851026199435c82430f26202c40c8255004e247c35f88870f8e18ec45e86930e86133c18385c5118e01a40338065039e04dc09d82ef04de1fbc21084fd057e0af436d81050985018e005807b05d20b5416982c100d2019c0e38065013a1bdc28f816880470e7413b8664803b0d04441843504a60634428881910260d0421a8385110e1f1c3e2801d0ede1d0c442401d91061dcc1ed80e90042008c00e825503060a6c179810101ba09d403181e10122024c029418d9032204c1a0888304aa10d41f384af09de03a444387c70f8a22140c682770a061d0c2e2418d8cca22120aac0af07d61d84276880681b7002c0cd80da822b1cac43f8115086a09541ed85a302aa0cf4035802f03190556460815501420dd210dc851086a0ba403186e084331e4c05f41ed88821e020f5c3dd067e1f5a0f3c32909dd076e0cb878e83af283456581e9112e16440e2c645075506960cd87e2831b1bdc38f40bf910e1a4c4b24097959621d405781d307d62a44440887f14fa170c483849480db05342c3406b804e0d0419487d280bb0eb425a8475110d016621686eb00162b2a019c5b111e60632014c36f06be169c56580ae804f220c1ed8885102e20740d28277004e1e4c2f34027886a0954442800b00da06940138817101a2074035833b10fe00cc13b80bf012e01740f680c100b200a4149405d8066025c02e406b910a01ac428880d103610d419d8283001609541be831305e60e5c20083f9036d02fe43f87970d52221c1e2869a812f09dc3cf85ee80bb032c02e80290525009e43f8715022a025c1fb83ff039a0d0c05f802702a906de44385d10f2e13ea0d2c4470979025e0d280750e2a0fdc05c406d812e06dc44387f705862214035880d103620744a8879300d906de04b82c30596221440b880d103a25443c983db07fa0fe41fd800b033e12f41da8549019a163c1a982b9016a072443980830a3614643df406d80da221a04bc43510362034442819f00d6207404b844712a20cec37e88870fee1e4c036c69311ea01b204cc0a30e11025e0cf840a80db172c2d6406b910a214412a8817103a10d4005807b00d610041fd83f900da025c03282f1036e12f2035c07b04aa01ac04c81b7088e12f20dbc2770bb2145c0f541ab91ee06aa0dac2b3174906ae3d388ef0c4106a631b878b0c6902de54880b7110100de2ee80368347100c0a6418d8bbe1a8422b8321116a19c40c5c41908920c2a01bc71717e200da075c21901d505b647b849911de1e120b4c025019503ce1de83d3076d01ce22b80e4806f05b40b48072801703cc43f800b1106200c443857d107e00dc440888509960b120c3c553118903ce005888501e6220a030cbdf096212943c2803d17ea1c3c1eb87db00c100f65ef88d5007905fe5ef863d07ae115c33e82e10b0d00f621487850326016c2ad803c82d70d041d34143910a253c33240f38e56210c2fd861081cb314c07240b790fe29f40f3407397e22f7c2ef8391082616c2005c885006e220405b888700e61cac0bf800b01e6168419840b7816e00d444140b7801617fc03988850e56210c3c980f3006e22043348883016e218c42d8329086a212c1ed82530ee6)) (q (ReplayFast.packedGroup 6 0x148c03d8023039500b621a8883001600b40138009123e221400e8749110e194c20d80310e56217402386c50066248443f8043001600b40138009123e221400e8749110e194c20d8435008e217444180310e561b1401980250516248443f81c9023a055c2758064808700ec4404033910e220c12a807b00ea1b0c1ed817a806302e41c3811900ea07343618098805b220c0048515005a0f6c442885d0016011c00e8027123e10d43a4872b00ba01ac443820504a61afc1d940258dee1f5413f4009808e221400e888304aa247c21a83db004a07ac019887f001200c421a885111060094004800b15962c2402386e3141a21d4057803314fa062429583eb122624541ed8c11110a007412a8ba5004e2fc4629884f1096247c224844100862f7c395806b0cf21d642e38887188e20e456f8493084a200c3758b8f000e22b40c988d50e2e0e8444b80e50a0e20da018c3ad094e22bc19e851f10de123437b80311092012c01c84a3008a010c0408047004a1b8c019887f086a220c12a81eb07b6221400e884f10960c44220826d082a0c3c22983ad115e221c1e4833d0a3e21bc2f5845d0dee012c251868b0e561e4c24186931236167c2bc86db04c613f40d7877f00d50116443812b0e561e4c24186930a1a12fc2bc85888013002409e83e08087002c5658b0910a2011c01286e3141a21d4057803314fa062429583eb1226245421a888304aa07ac1ed8c11110a2e940138c5300a22bcc57a86450c7e1eec433804d0c36185c0f980050086128c14d893f008a0c5c28081f911c211e419989f9188a0e2c11e82e5171e07d2028c081008e009421a888304aa07ac1ed801d004e0144029805502460184202819d0726033c1c6817880ab10d4428888304aa221402383db004a07ac3718043004e00745848a0d006629f4028851f00162b2c43a80af031214ac1f58913122a30445d28c5300aa112438f84a70f32082c29886f7188a0ccc016804b12c60bdc2518adf02661bac44b86ed0dde1bd438b840f0326167c2c2843e80ab22143958851008e1b8c506888307b6304400e8ba5004e10d433c806b09ea221c1d989f9042a079c02a4053886a220c12a81eb008e0c5c17a839d0436113a028c885002a0cf41a2894b110e112433c4033808e009421a888304aa07ac442801d004e22e44438033089219e2026c2a905560642021c31f05321a2c3ab803f06ee038a019c60511ba21ba012c88307b62c240058acb008e3044442801d10a209545d2802717e2314c48f843515220f3c0198881004a29f444183db008e22344438885003a009c48f8679107a1cac224861109b20eb43cc88af067a1b2c34987930a3e15e42d787dd0db61b74438894504b61dfc3bd80ab0e7e01440dd403390fe29fc4468887188a014c17e808100ce06241f5852b0cf220f439589130892184448a84d9075a22bc5c7833d0d2622b428f86d9096621c41058115005a1cfc01782f70f1a014431b84a500861e4c5c7877f0a021b4c4fc80bb0065010e026850301c6231c1698043125e037a026c04d01c21d74169892f0085014e44183db008e22344438885003a009c48f8679107a1cac224861109b20eb4457833d0d261e4c10c88bd0a3e16b40f186d90efe1dec438820b04c21cfc14281b101c1009658480471822221400e802710a210d401280530cf2221a033c88304aa283418e82af01ba0ba2029c00b15962a441e78361115614ac1f58913122a220c1ed8255174a314c24980350652200c56f85a304a60ecc5c786eb070a0d3c1aa8353115a311c033871700da064c0e8820d120e255402940679596220c0488897141a238418e803e804b220c0238449094e2214023888307b6002c033819d0c1a065c56f844909b22b2c5848a91079e0d84455852b07d6244c48a88810b8630444288255174a009c6298435188a024c62288870016019c0cb8adf033a202440a844915962c2454883cf06c222ac29583eb1226245444085c3008e30444428ba51106009c6298851086a009444183db09b2095418e82970a7600fc0748959014a1cb41418377121622f2012ca0d0122241c37a88b3004a006c00f88671222023403640258b86002c565819715be22cc5d286f5078e311402388830892221442b88091612304400e802710a22fc4629884f013a0bf40d484a5004a03a43768717110e1a4c3ee86d90fda1e3400187a7011a1774475845700d100965d288830dea19bc1e38c45110e0f6c22484d904aa2ee42518503056e02a40408235061a1bdc28f80250186032c1058501030d02a65c787930d261c5c3ee81930382150c2a284dd0efe1b4c3b1409d8cde0f1c6228887110a215c40488150892220c1ed800b008e30444288255174a009c5f88c53109e2f7c15984b1094a02742588c45110e2b2c07486ed0aa2318438787ed0fb6000c07b409d97720a6c28182b706060c6c07d8457048231840e088a1072a15143af807b0efe145c280812b0f660322049cc5f04a60cf4430851f0a6e00b41058a0d0122241c37a88b300da0744046819315e607f4470871701aa2e3c37682a1114614b2036c8f7035604fa034c62b00d9019e03380470892220c19e83db0759019e023888307b6112426c886e808f221400e8851110610d413b806708922054404885d001609ac13a82730dee018c2d18253008e) (q (ReplayFast.packedGroup 6 0xf8c4294005910a001442e80211102170c43f8005126a00ac0058449154a1e4c01880211102170c43f800500ae11243b3895b110500c64438031107a220c19d882109e225040a48713019a02fa018c00500ae221c0328031103e204c01088810b8621fc0028703001611244368aa5110613c411c81490336003c2f0819900ba21a409684de80630194443883d0f26008444085c310fe001402b8935031e2a9c55281950e06002c224886d0062220c278823903320f6c0a483cb0336003c2f084d901b6017443487c3025a09dc20782db001207dc03b807d09d215b2032c887107a015c1a0803101662182018c005022e00242344021800a112401080650062068410480b301622182032c88510ba0012018c031110a00841a080050892067c0cd819d126a0024414883d110e12ac4414031800a112410480b1016622140108341046e14740048887107a11a2010c00500422174442402180ca066c55280050892083c0ac85e1023a1424018870d10fe001443685cd00562a9c552817d0336221449a82b9110e1fdc3c9883d09060084244825d103e0a14262877c80cb001422480571296220a018c0570062001422484ab110500c60028449154a066c0898159041d00ae0028449005600c42e18371110100ae002888510ba015c224827100ca00ac2c94065800a112444085c30f3621fa02bc0050892004c006402b800a112455280b30056057c10540059106001444085c310fe015c0cd819d0b9224e40198125110d015e02b8885088e01b4032858f0979015e03680051102170c43f800b110a015c004806d110a20f441787c50cca1ae40494057910e046c3b3807308361634037805680e7199435b86b9012501b6395888480af08dc02b4033833e00ca02ac081001621fc443823b082e069403c86b0809f1ab42b44033834200241584021910e1a3c093833f0b6a0dec45f82ee800b2214386887f154a21ac02a8033000a00243ca86f3045e182c198400580f600843578877009e283432b800b15960f3c386887f110600ec584852b080e0fac4898ba5053a1bec5538aa502fa001402a886b0b9a13cc41e8839106a0274051857503b627e456f845105ca190c47b81ab0c6201cc124808704d601b424e407b90d6029428b85c510d600cc3868aa510fe015404f807b00121bcc117860b066102965d2870d10fe14cc0bb8877009e283432b800b15960f3c441803b161214ac34080ff10da23845538aa502fa1abc0028033088a110402a886b00120294053888310d6002c552870d10fe01540198441088a2a9c0be86af000a013c50680ff10da23845d2853302ee21dc32b8acb079e00ec584852b0d020294487858f063e057c1ce40a7842206843798839106a0272052c00b159621dc1e7865707d61c3443f888300762c244898ba503b62b7c37588970dea17345538aa502fa13cc0c0857513f2114447b81ab0c62021c108815f02b2029444183e300162114135841b0ffa01ec1518341026e0dea052c0730cca171435c850d0c75021e0058acb079e195c1f5891315be1bac44b86f50aea27e422881ab11ee00240d087a50562221c3278072809f0884056804f010e220a027c0a50e1a21fc0568477033a066c11085c31106013c2e4831d01b10296386887f0076220a019caa50e1a21fc02a886b014a0d040198679016602c411b8886814b220c2ae82770cc901564358447033e0154052819f088e0d1c1a4886f0076220a052c0a50076220a052c20f02c2163c1d640738aea27e46088b8f0aae18b445380728147145c2e240938012024a04fc70d10fe20e441a809d954e2a943db81728133181c004882a8127122c415407d862e1752019c009104a00cc20e407b801220ba036c15f042101ae0058acb141a195c37581d7081a1c340a840538b02135c31440179596014a00ac449002e00540088027110501a6184807d01f20302033c40d112e07142b8400d801a005449340658a2e144c10440638a2e194410440618ce619ac107405d8ce619b410740558a2e144c10440538f0a07440b64051845e12da023c88301a6039c22f403f91b60aca019c009014d00b628b8513042100761ed84d8801f220c0cd803f002e0ae41ed804707b6066c01f88850e563044584883d17be004c1e386930f2613e4007834118a600b4442872b107a0ae422480330eb20074158402d89b21fd40168209041e09dc50685170ce602d403b85db0ea2246c5f880390a52081c4fc8b8f10ea002c56580af06be10e43228adf0ec2244c32a80090e1e207c11884e30a721ab45118489040229fc0a786eb0876311444b8550801f2214395883d0572003c22480330eb1003e005819b007e221410485170f2e003c41e83c70d261b641ed88850f261a4c1e3872b107a0ae400488290c161cbc4668751063e09ac14382550535011e02383411206050a023c0470892018c2784047910a1cac41e8033104d003e00b800f00260d6c0124045907a1cc442640438c0e0024395885d056100fe35e8607110a21743a4801d056100ce27c81bf066100c643f83cd02a500b61a083db06d9009e43082388047028c04f81c68013011c442801d1106009c48f80090e92221c0118205094d008e00e8885123e009c004865308361d24443872b10ba002c02388511106095421a802d065a1b141ed8253007e) (ReplayFast.packedGroup 6 0xec5848875015e1854489805d182229f403289070b7600fc04a802b174a1c5c06680e8807f2a4400c8a0d14fa241c04c800901ca2e3c442803b1612002c5658875015e074c30a891315be1bac6088005011e27e42398883174a00fc01b809c811f2e3c00c8a0d00162b2c442803b1612019443a80af03a6185448981a70b762b7c05b8a7d15221bac02e8c11018e023c233808b08520272047c019141a002c0028adf0122010c24c408580162b2c56f8019141a03245d2888300fa244c10088ad1076239c05f407d974a220c0058acb0032283443a80af15be1bac30a809a804712d40118886808f0264004812101ad008e04c8009107a1dd406b4019910a00ec05680230132002400c841b008e1ae435b848b0de60822023c0ad00461c7c04340239106002404c80190836068406b83410de606740cd8238803f022c21e866301e9006600c808f003e006c056888307b6095403e8019015a008c1a080468047220c1ed8797004501f644384cd02320214401838700fa0ca443f80a106fa17241b3836b084a02e43c98431019e085434a83c707821c9407682b5020a1b6c01c84910189008e0058022811f002c0ce808e81770f6c30640b983de03aa047c0750171011e41e80990012035c07f80de803300640238883054e09ac0674047910a02ec0478019110609ac0568047017a200c44340bd8c12182c275826b013220f43cb83250dce21fc1e6811709aa038205dc08f0032220c1358885015a026400480bb0032200c44140bb910e20f43cb86f301ae05ac023828d051e032a047c885007602b400c88830202200c443405180160d741ad81c880932e944418b8f02e21bec2824019803222140248449007603e200cc0990032038c0a3814506610066443888500762c2456f800b1596049402886eb0032225c2838b8f15220d6421c83cf0c2a244c32a8049011e221c442803b1612002c565812515220f3c028861512262b7c3758b8f0092220c5d280d9115a2f7c27f408f811e221444087930055023e5f885df011e220c06e80b0811f304404e402b910a02642f787ff0a4e189a00cc02b0e1600645c7888500762c240058acb024a2a441e780510c2a244c2dd888706b210e432a8adf0dd622043c98c11009202642f78883174a1adc06c8bdf017613fc04e80bd0a4e023a015cb8f110a00ec584800b1596049454883cf00a2185448985bb188e221c1ac84390caa3044024820d0056220c5d2839f01b21c5c629803c81bb03645ef402b910a1e4c04c85ef110609dc18e802a80a322044428793013200240fd89f90cde152c2ba8501066214fc02880dc81b3020406c41258092221401d80ad0442093c48b40e3907a0264071815d01250126441827500920aba091c099001220f402287c701ad046e2af87f708fe0a0208ac48b01c90436194824a82030264108820b089200ca07fc1a10e3d0266395888480bb221401d8b0900162b2c1ac88991229010e04681c508c900ee01d8043110d015e44183db04aa140a01dc85d00ba0ca401d83c511060f6c1d9403b8076220443f85990a2621743958099106a20e400583291106163c1ed83b30f261b14382802b01fe1eb410280570f6e1afc24b847d025a1eba07fc85d0e56144c441858f094d03f6072809c81b3020c2a3403b910600ec49d887f0c0e002442e804301b21e44443834104ee1cca07dc44910ba087207cc0151249028e3d38428804b00940514043804a010a04cc0250131013e012804e801f00940074045804a0112049c025012503de012817e807b009401e405b804a016a07ac025048103a6012813e81cf00940c940e5804a0ac2071c0250c750386012879481bf009433c40dd804a1394004856a81b300942b040d7804a20a206ac0251049034e012882a81a3220c02688d708f1027e22b845b00c71154352821300c5025e56586eb013e07a45798af510da1c0c0fb403f974a2b2c548835917e2025c05b844d122a20142588507007d026e04d84fe806f22b456584c103d213fc01b40cf83b2220a00bcacb0dd6050400b40cd95961e9c0e88620819321d405783eb0ec2071410040c795be2b2c0a880c680cb019443f40c7941a02340e2845080bf0ca4219805e8187065c22487a8814b0c7c052860e817f0b7446a40bd97e2238c2ef40bb834e05d205ac1c313f102c6258870102e902ae443887f0156112449940ab910e21fc04382771171027622b867d188e221c6298493013902a656588e103ca187a053c52108b1029644182a50529028e0ef81a100120ac204fc8db000a22ca011c02305ce11f204ec6a10cce018a02bc26504fa015a006c0130019018e03180250641011e06b804681230bec0eb404f8012013a043c6651109020e00581a480fb066c0864079801601e203dc1ab110501ce0b6888280df002c247406d87d614ac4b5406594fa0242031c18b004a0be202fc3db04aa148c02f405d910a144c395858e80af09e419c403182960ed2012c883004a09dc22384bc804b0094442819f0f42111c3c9866500c6176a012c00b110a0cec3d08447121e220c4ae80310f261e444118811097a09cc13a8025128202fa012c42b12ba22140cf833b088e102437e88a908c20b2c43f82b90cf600944408083023e126c3df4031910609ac22384bc802f1c5c00b402b91060f6c2bf40219106)))) (q (q (ReplayFast.packedGroup 6 0x153438b88e9044601fc3d3402b9106000c442803b1612006456f806b004a2a4c53e8a7f023e00a4015844901c500ae442803b0006003400c802514fe2c2456f806b1526047c53e888307c621840718015004e00c446e85b48053000c059802f07d90096442803b16120064506800b15962b7c02c8066802f221401d85170a1a144400b820908920094443883d009d009600188850076145c00b820908922b7c00c8a0d10ea00a40058acb0a0227e40648b09122611342868c11013200240128bdf0662021c3048883122a09dc015802d088a110419480d5042a2e3c33982170452021419180b117e20c1407e402b800609dc1ee8462804b221401d8b0900162b2c56f8019141a14044fc80c9122621d4014844d002e077c53e805900ce19fc04085ab0006145c10484490a22038c62384930a1a304404c8009066218244418ba5005a111422080d518a614d437a8673042e08a45c785850646008e38b80e6802f005c0118277010d008e44285170006006428681a10012026400b819b033a00ac442803b1612002c5658adf0032283428089f90192244c0cd819d0342002404c80170066221c00183dd00462e3c4468a7d00b2019c2dd88750052113432a849318a6311c06a80d3182200043a18229106a20e45d28717068a0092015c27f008200ec584800b15962b7c506850113f203244898033110e0f740118b8f111a29f402c80670b761e941d983bb075a07fc22084450156121443a8029089a19542498c53188e03540698793110620d41988839009621241168229044e2e9401c87170b6e00ac3a3825505221b6c3fe871d084a040c3e08283112203c40f8884080573044012cbdf007a06d45dc8bbb0d3a03a438d81ad0645008e1388462802f000c224819d0336068444185c907c6008a001c883002e112400180250cc2221a012c885110200dc0008025091600ac08f887e804b00dc5488019141a00ac53e800b1596221401d8b0900ca21fc012883d17be005c001826b0b52112456f81d310ea02bc30a891300ba22046088099000a002406b8c53068205ac40183db04a203cc1e48c45007e152c0dc89f9174a04b406386f5056623dc0398971016200f407b8431073203441ec403f801222042af8885023e011201bc83d002e000c135844907b600dc0d08046806f221400b8025001e00ec224886e8057005c001826b08920f6c45240258006221400b826b004a0684224803b07b6136411a886e804b000c13583db002e112441e8046802f012444380031006220a001ca9100162b2c00c8a0d03a6221401d8b0910ea02bc30a891300ba22046088005171e005c43f8a7f120e2e944418793006e220c442803b107a00fc442800b0f2e005c43f80990006009420b8083002a01e43584003988a22143c98019141a074c440800b15be00ec5848a91002e29fc4838097171e2e9438b8acb10ea02bc30a89130b760014459805d0cde30440048c5300062ee45dd88b7113606140bb863f0d3a1c6c3b588f3011a01ec21480e900b6139c015845710b2215c045805302c618b42ca80b507b1000e6298019141a074c440800b15be221401d8b091522005c53f8907012e2e3c5d28717159621d40578615122616ec00288b300ba3044001808d00861eec4fc81650a02152c07385270559000e6088019141a074c440800b15be221401d8b091522005c53f8907012e2e3c5d28717159621d40578615122616ec02e80a3094a1e9c6298793000a23ac316808b08ae018c02d814d0346317c630839909ce00ac1cb87ed10b2215c00181c1086e233c4fc403f801e01242248015001a21bc2e481a107b6011a01bc88700aa1d9c5ef803f00fa02c4224802b006e0272024c885010e1ae4071403f801a256a00bc883174a01dc0248887007e11245c78a9115be002c5658019141a074c442803b161221d405786151226017460888ad0be629f403289070e2e0334214809d0116005c5ef8111110a00ec040808310dd01de0248887007e1124441819d03360f6c2a44049910a00fc2248881023e0264004883d0abe0124245828101ae0a2c441834100ee066c11c4077813222042af88850092220c08f848b04aa20f400480d706820a040dc812d07b60de43a184bf0fee00fc2248015013220f400480d7068222143cb86930f2600ec023886f04ee003c2f080830da61d8c17740499102221401f8449023e00ec0ae80010246068404a8885007e215c2b187f70d6e1b94122885906ae0064440811f02ba048c0d0856713f21e4c36987c5000200ec584800b1596283443a80af03a618544898b8f011e16ec349883d08922a4456f805d1822024414285590e4616440468467019a10a46298077110a00ec5848b8f003228340058acb000a2b7c1f9804880ef18b4045809f110a1adc3c98c110132053403b8116812b003c4374049809229f4084886e81230204442803b0db2020c437408f9102157c3fb803f0032221408f8adf00162b2c50681d30dd619bc548803b161202640028897012227e42b384910f3a1404245828109c612841f285250e3212a43bd824680fb2e3c442803b1612006450681d300f900fe04c803f0c12182c198403f8132002406a80e50682221c01f83c5129e021a01fc0191102221404c800901ca221c2498c53188e034c5c78a9115be002c5658a0d03a6) (ReplayFast.packedGroup 5 0x26001801b00bd001e0018007110e00d444140078d721adc0048114800b1e5c001819700160d2c02883b28007220c00288870006221401d867b000e112400684aa800f0014443801700321ffc00183e3065209542128885013217145d287b70926314c623803b161230440058acb141a21d40578adf0f26163c28585350dd2139445c8057171e1114220809314fa013441a883903121d8400386eb00da244c44b88ad00450016442803b004201244418449000a20f40164021801e20f40248883089200b44938014800b2e94442803b1612002c5658019141a21d40578049005e220c0148a7d0312185448980050dea01b443f87f700061124006802b0042005c04c802710c20ae40cd85b506e21424030811d171e1c5c2148c53004a22146228c1100160024387805b08ae177427386390466207c40781b6804b20f4349879309061b4c18c825f103e18742cd4005809200bc441802914fa009400289f88053221401d8449001a00a400a80db04fd00be02484490836220c016800307c61054442803b001a00ac3cb8861004e14241b68107033616d4360810b024e083c474887f04461a4c3c98833125a0dec1778039072e01a41c7402d80060f8c442803b016609d420e8046805701244428797005e000c01d8449001a12ac4414021910a1e5c001803b110600840248449001a00bc2554021910600ac4fc8021000a00a4442802b13f200b42248883000600ec00a88dd124e043c2da402f8106003a002c8850f3a000c01d8b090032283404c800b159600140048adf10fe29f43fb849103121bac0f48897120e1eec4338a93005e182c27181b9014e16f42df853c805f157c442811f0006220c1f18017013213ac08d85db04d60292010c02b13f200b444180210052220c00188850076112400a88dd124e043c2da4021805627e40168449110a1e74001888307c62e940058797002e00ec5848acb0032283443a80af01320014004887f14fa1fdc0c4861512261bd403d883d0d26152c2b984eb047e2334373836504d60c7c15380d709ee00843fe829f034219743da80a902de25f2016c8850f3a005c04c800901ca1204272848a80572e94441888500762c2400c8a0d00162b2c56f80c9122600ac37a82b317be01240178029005900be442803b1612002c5658adf003228340648913174a00ac0248449107a1bd403d800311060f8c00b8099001221fc06385731526047c0178b8f06ca09ac06b83b10c16122c37688cd04ae158a017ca7d10fe221401d8b0900162b2c56f8019141a032448986f50e2e1e9c06688b702ee1592016c4490006221401d800b03da25a400a8b8f11ba)) (q (ReplayFast.packedGroup 3 0x1c22481971106083c13a800b03aa07742d580750b9208dc08940098006220c003800504e600ec2248197001e21ba002c0071106112400e8003000a001c0388015110600442248026800b0014443800f001100560018007089200ec28f84b28013000c00384490076065c00a4005800a043444140059106005c0018883000e0f6c0028c4709262e3c5d2803b001603ec50680c315962c241e280650e2e2a441e7865707d6244c456806d17be190405880090f0a314c00f40098006220c03780090419005e001803b0102020c0038449032e04444374015802a21ba006c003000e00ec22485170965001e043872b000d) (q (ReplayFast.packedGroup 2 0x15cc00a80031106095400383db0f260014135803b0186220400080bb001a0a04146828f050e02240de80c100ae0adc33780ee8017220c003800504d611241ed84d9046a0052004c883000e001413584490f35001600180090026220c09480048013000c4418005001201c42e440098012001444380030076) (ReplayFast.packedGroup 1 0x221400288830002200c44340018006001c0058693107a13e401d800f001221fc0618881023e1e5c00288831006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8044000206000008000008000000000000880048000001820040020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8044000206000008000008000000000000880048000001820040020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8044000206000008000008000000000000880048000001820040020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 42, 53, 59, 60, 87, 90, 103, 107, 159, 183, 205, 206, 213, 230, 234, 243] 0x8044000206000008000008000000000000880048000001820040020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
