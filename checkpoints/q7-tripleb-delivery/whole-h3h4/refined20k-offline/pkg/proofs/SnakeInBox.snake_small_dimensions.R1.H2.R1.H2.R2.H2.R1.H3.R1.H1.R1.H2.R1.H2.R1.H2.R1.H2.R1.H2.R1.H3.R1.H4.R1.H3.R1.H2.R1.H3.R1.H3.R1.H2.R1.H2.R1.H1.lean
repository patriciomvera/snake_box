import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4748d1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762d459833) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1141fb)) (.fork (leaf 0x1131ab) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x15a2a452825) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be36c6985b)) (.fork (leaf 0x16228448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43a869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14620c11803)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc357f2fc)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce33c63847)) (.fork (leaf 0xf21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x14227448821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c234467891)) (.fork (leaf 0xea1942a835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x87)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de39c718a7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbbd702de)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22a453889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f22e45b839) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x14622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c457831) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x10f1ed)) (.fork (leaf 0x14227c4d897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd219431845) (leaf 0xcad8e240)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1c22844f899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc59893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f478881)) (.fork (leaf 0x17a2c45688d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722644b889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6d66234)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ba3346584d)) (.fork (leaf 0xda1942682d) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722dc5a839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622bc56831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2844e81d) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc758723e)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b234464889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c629c51883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2fc588af) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c63867)) (.fork (leaf 0x1762744d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xbfd782ee)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c434851) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6789f)) (.fork (leaf 0x10e195) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1101b9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea35462895)) (.fork (leaf 0x15224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c456831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xced96242)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1822844f89d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235c4b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc59893) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb4d62234)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da334658c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x110619268))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x15222414809)) (.fork (leaf 0x1622bc568a9) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1ba2744d895) (leaf 0x12964b494))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11f80e)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3184b) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e27c4788b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xde1ac33863)) (.fork (leaf 0x16a2944a835) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc39857) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5d03a)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbdd742e6)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c43786d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1be35c678c7)) (.fork (leaf 0x1722d454839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a855)) (.fork (leaf 0x18628c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1941a825)) (.fork (leaf 0x1822c456891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x121892)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1c22844e899) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d42a835) (leaf 0x12b826))) (.fork (.fork (leaf 0x109147) (leaf 0x2023c460881)) (.fork (leaf 0x1da2c45682d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b22644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb8d6a236)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13a2644a893) (leaf 0x13583a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043c861) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee15c1b817)) (.fork (leaf 0x1822c457891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x120810)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e29c4b837) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae35469893)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2bc4782f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645488))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11e80c)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea19422825) (leaf 0xd0d9a244)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123816))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15626c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215429815) (leaf 0xba15426845)) (.fork (leaf 0x1e62d459893) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439865) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11a804)) (.fork (leaf 0x1762cc5583b) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1da1b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1171a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a22c448889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e635469853)) (.fork (leaf 0x1021e42c839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12222408809)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744d895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc4581300)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844e821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b899)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2f45a835) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d432835) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5702e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbcd722e2)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a3144684d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746689d)) (.fork (leaf 0x16a2744c895) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822e45a899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235462855)) (.fork (leaf 0x14624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xcbd9031e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d432855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e478881)) (.fork (leaf 0x1da2c45688d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422644a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb7d68236)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822e45b899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e634c49853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc7d8830e)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646a899)) (.fork (leaf 0x14224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc53897) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x15e29c4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc0d7a2f2)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x15226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x122814)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14227c4e821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15a2744688b) (leaf 0x106605262))) (.fork (.fork (leaf 0xba15422815) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc59833) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32855) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc78881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639c71863)) (.fork (leaf 0x13225c4a889) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb5d64234)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1b43284d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a625449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc5a899) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc56891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ba2844e895) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc658523e)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629c51883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x133836))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7506a)) (.fork (leaf 0x1622bc5582f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1de39c53867)) (.fork (leaf 0x1762744d893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11d88a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c437831) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22e454889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1722d44c839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3746a855)) (.fork (leaf 0x110a1f) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c456891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de39c678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xcdd94242)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 8 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44680d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ea2e45a895) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d432835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x85)) (.fork (leaf 0x1da2b45282d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22844c889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb9d6c236)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f22e45b899) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3646a895)) (.fork (leaf 0x102181) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3345686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc9d8c240)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 63 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b43582d) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63746d85b)) (.fork (leaf 0x16224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b635469893)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc2d7e23c)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be33c658c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1722d41c835)) (.fork (leaf 0x1762d459893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c244)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623c45883) (leaf 0x131832))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x20230440841)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb355f2bc)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0xda1ac3282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10f1f5)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e635469893)) (.fork (leaf 0x1021e434839) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128649276))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc3d802fe)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19231c62889)) (.fork (leaf 0x1d21e434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844e821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x15e27c4888f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d452835) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2744d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbc5712e0)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x128820))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822e45a8a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235462895)) (.fork (leaf 0x18622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7a0d416825)) (.fork (leaf 0x1822c4568a9) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1181ed)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219431825) (leaf 0xcb58f240)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 7 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62dc59833) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c2344678cd)) (.fork (leaf 0xea1cc2a835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x2023f460881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11b806)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c69893)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13c848))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc758730c)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d234464889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1662ac51883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xc05792f0)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0xee1cc31833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35462855)) (.fork (leaf 0x19224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xcf597242)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a32462845)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c22844f89d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639c718a3)) (.fork (leaf 0x10d197) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb5563234)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x110619430))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f42e83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1822c4578ad) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11f88e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c629451883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2d44a835) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6a054)) (.fork (leaf 0x1622bc558a7) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11d80a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c437869) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d22c454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1de39c678c7)) (.fork (leaf 0x1f22e45a899) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b23544a855)) (.fork (leaf 0x10ea1b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xcd593242)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2744680d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2e45a835) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d432855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722844c889) (leaf 0x139842))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1722dc54839) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x120890)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e88c)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de3446784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2ec5983b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762d4598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd159b244)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19a31461845)) (.fork (leaf 0xde1a433827) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14227c4e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b235c69857)) (.fork (leaf 0x1962ac45883) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15429815) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc598a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d439855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb4561234)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b635c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744d895) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc4d82302)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a432829) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23646b859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2d452895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ea1d42a835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ce38c63867)) (.fork (leaf 0x17627c4e89b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbd5732e4)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10413f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3646a895)) (.fork (leaf 0x18624c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x15a29416825)) (.fork (leaf 0x1622b454831) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2844f897) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x121812)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1822844e899) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44888d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec59893) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d432835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e460881)) (.fork (leaf 0x1622b44682d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3a473867)) (.fork (leaf 0x1722644a889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45b839) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235469895)) (.fork (leaf 0x2022043f879) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc54831) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1101e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc8589310)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646a859)) (.fork (leaf 0x16224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc157b2f4)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17a2ec5583b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3544a855)) (.fork (leaf 0x19226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2d459893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x114a27)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda19422825) (leaf 0x122894)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744688b) (leaf 0x106605408))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc32835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b45282d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1422644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb6565234)) (.fork (leaf 0x1f62ec5583b) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3785f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xda1341680d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15a6ad558)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x1422744a81d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc6d8623e)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629c51883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc598a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc33857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x79072)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b62744d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xbf57723a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1a233c668cb)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba3544a855)) (.fork (leaf 0x13224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b448831) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be27c4d897) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xce595242)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21c434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b859)) (.fork (leaf 0x13e2444788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722d44a835) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d42a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c63867)) (.fork (leaf 0x1b22e44c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba56d236)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722dc4c839) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3646a855)) (.fork (leaf 0x12622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xca58d240)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b435865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a224446889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b635469853)) (.fork (leaf 0x1021e43b859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12620c09803)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc357f23c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x110a1f)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb255d2b8)) (.fork (leaf 0x17e2ec5583b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15623445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c336)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88a1b0c893112a2aea1a8c5d51696174a1a4ca47149a2aea1a3c17103a90d0e4428b6f11050d063d5832e867f0894554416b82d62aaa19ec2d904c508861108aa88677294c39d433991a2073a19bc70b155d0cd61e283cb04c62aba199c47b155d0cbe4ab85b50ba90cb60ea82d71026222a07ecaa501fa11640a24327954e295439d432383b61c0c31e8636861b28f451443098ca6073a175c2eb0fd90c1e1ac835503a10c164f78147828e2a9217fca6f1476276c54342f3801229d44f58a4b15150bc65578a37148a0b6a175c76505d31d8c16b42e3910e2dac44542db955e28bc5ba8a2a85b326244c581ce85af225c44881d485ab294455742d3877e120a166c913059905ae0b588ff059b245c0ea41e5954e12cc04981e4858f2bf439642c5896611da15dc8b51172073a0b5caab11f605ac47f42b585de0bac0e642b3855e0982158cf7f1f1d08a61148da6855b08a46d242ab8452368a152c2291b410a8e1148d9e83fb07f465a42a183fa32ca14fc1fd19610a760fe8cae853707f465642018402329a14cc20119450a5e1008ca0852b080464f429384023272101c20319050a461018c80851f080c63f428d840631f2145c20318f509ee0058c7284f3092c611427584963082139c24b183d09c61258c1c84df08545fe422d845a2fb2136c22d17d508de11b8bde849f08dc5ee4205979e093c1028bc084d7093c5de4269953a190a043ca9b010d016e54f805a84c7294440f89b684c30e4c1c1425f8b7e29ec3cf425d85f2073212bc6130c2a2aea11fcdbf10423702114cd9b0002367210bc93d073e0e1a0a2c1451549081e5fa8bf7010b15b40428aaa812b161c04a8aa6840731dc0ed8c788403326464d80ff954a03fc32c8aa683ff32145738c8683fb32a40ef8caa81d731946318ae11879002e0058c5118c1002e12b80eb049630941208c17047e300c1168bf3040207fc1018207042e07f40058f8d1f162e0a005c00b172107f60fe8b9e842f085c5d44207840e2eda101c203178d07fe0ff8bd6840308a45f240eb8496090410a822d046e30e461d8c291846304c60a8c0717fe2fb45ef825d040a08045df8bc117762ebc0758bac84bb2f3c2f68bca84af092c1208215189a313c61e8253186a308c60a8bfd17ea2b545fb4253987a309c56f8c28849f093c5d581d71759093e1008bae849730640ee8c1a8483085411f8c00842b09041258215040a08045e88bd317962efc5e08bbb175e037c5d6424b846e2f82120c22d17dd08fe11f823704522f8a11fc22d17e108de5ec800317b508b65f381d917d108a60ff821517a907fe10181ff1789080e10382031769081e10b8207174d085e10b82291f163e245c0422980162e3a10bc1fd173908560ff8205178507fe10181ff1765080e10382031749081e10382151f123e1c5bf421580162e32103c1fd173508160ff8201176107fe10181ff1745080e10182051f0e3e145be420580162e2a101c1fd173108060ff8ba10402080c7c18f8116f1080e0058b86840307f45ca41ff83fe08047c28f8316f508060058b8883ff2e5c0feca9f1725002e54d8b8480130024598800a83f70024597800a83d30024596800a83cf0024595800a83c30024590800a800f0024581800a800b0014565800683bf0014564800683bb0014563800680070014562800680030004561800283b70004560800283b3000455f800283af000455e800283ab2a8454e8ab683a32a7c54d8ab4839f2a745508ab2839b2a6c54f8ab08397002c54b80088393002c54a8008838f002c5498008838b002c547800883872a2400541c19506002a0dfca67001506d6532800a834b298400541a19402002a0cec9ff0015066e4fe800a833327e40054173930a002a0b8c835000d05be419800682db20bc003416b905a001a0b4c829000d059e3fe800282cb1fdc00141618fe2000a0aec7e90015052e3f2800a828719b400341418cd6001a09ec667000d04e63308006826b197c00341318cba001a097c635000504763188002823718b400141198b3a001a08bc59b000d04562cb80068227165400341118b26001a087c591000d04362c780068217163400341098a86001a083c53b000d041629c8006820714d400341018a66001a079c501000503c627f800281d713f400140df89f6000a06dc00709f2001206cc00709ee001206bc00709ea001206ac00709e60012069c00709e20012068c00709de0012067c00309d20002065c00309ce0002063c00309ca000205dc00309c60002054c00309c20002053c00309be0002052c00909b2002a051c00909ae002a050c4c50011027e2618008813b1304004409b88e2002204cc46b0011025e1528004811b0a8c00240898542001203ac29f000901ce14e800480db0a6c002406b84ea0002034c2730001019e08c800480cb045c002406382260012030c10d0009017e06d800080ab0364000404b81ae000201fc0d5000100ee05480048073029c0024035814a0012018c0a3000900be0508004805b027c002402b813a0012014c06d0001009e0348000804b019c000402380c60012010c0310001007e0028027000d00760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1cfc55346238e822a9a310c73d154d186e00387ec862f0c5c555461580021ffa0f4c1e914d9184e00288368c2307ec266460f8f322aa22f9c795155116860ee85a08be3240455542f392ee0bca13bc00104ed178647f8aaa8a8f000c2a345cd83c2261a2e5c1db01b90c5618a8aaa86330c64555431b86362aaa18fc31f15550eee0f083ba863b0c7455545c983b201ba019c1d7006505260a48aa4886710cc556442d885a2ab2217c42f1559171e0ed863683d707ac55345c583f62a1a2d1ca2b155d167e5178aae8b3b0024545459b944e2aba2ccc79b1551165e5188aae8b2b28b4557459394522aba23cc479155d089e1138aa88b2307642ab44d58f3a2aa2263c79315510a3e00484d4846f0a3c11b8c6d18c61834632423798a208da15ecaa90f56131a15bc2b7057a07322c7caaf14a61c2c17a458d8f4e15ac2ec439f873e25441c2458b8a320fc207acaa501ea053c0a6458994f60e02043c085010d161e1708307064115de1e481cc8aeb10cc55645458a8a2f3211bc23718b10f561ea8f528ae30f547a84207840e2fe229bc537181115be05b81810a6506ee0db8ae9037514ce0ec82ef0a6515b66a187511a89156e556844313de0ef421945599cda246473745559a861d5c6a245539b02080c6bf45519aa2354c6a18d451a6e2bfc697454f9c2e226470c454d925e2aea2a5c0950126152639d8aa68a4f0e0456e83888a13116413a442b95560b841c9831e864f0b5c29381d4852328ec51b8aba84f70b841c3427588662c3c215426f8506096625083fc84a724544888aba84972aa4118822684832a9c2c28326842b117c21b42038fa62aa412c87dd154d065e0cb8195039908062c285f680d7075c284405f80be01ac0e641ff954e19343a5873e83fb0d5c1a98ab8801707fc14881fd040208b464b820304ea09bc00582150482092c6398c7504a609ec6148c650b8a2fda13dcbfd182a09ec6148c650bc2301a13dcc23181e308461b8c4918a23172137c26f186209ec0758c4484eb09ec07582751892317c0058c74852332dc66041ff99ae335414881ff19890a461168c9305320a84139ccb7197d08b61488273046e317c1168275189509ce638823718a2316211bc22d188e31141298205185908b6102826f1865081613985490a9608b411b85450409152e1038bfa8a9314dc6054545979214c45e545439b1a001c6c745419ba600146ea453f9bc220fc6f1453d9d4e260c75444919e46111479243d587aa3d3c2488f4c87ab0f54557453b9ede07ec7b842799eee00247bc427584de30dc13c85370482304a137c2750a76081c137453b8a6e303a29ccd430426351229bcc05012a301a29ace111c4a389c70b8e191c162c54701404d8a362a6c026453380f601ba297caaf145e28c446883a08a5b0754294c1dd03a1149e40488708a471d343a582d68a43228c55d451d91062234292850503aa227455d450591361412283c9d11381107e780841f1e05141645081d48a07230c2b085568a0317942ec44ff8b4616940e744fd954e15e42fc81170e8113ee27b876506c113e647c8aaa89ef1d9c3b582d689eb02440e844f39cda39bc210893715550bd65578a2716e228ba12ec2f504b907b60f68aa688fb11f455744e38bf6138c278c60703a913be0bb8179039913b6073814f024913ae0bc806e89d3110c1e383fc89cf02b405881cc89cb0f6c1ec81cc89c717ec08685f689c323ec55544df891a0f1424144dd83ea074226dc61915751366499893903a911162228aac89af2ab42198b130859134e4b48977157513461e5842c899f15842ea44cb8dda1ba455d406180c2074219cc8d30671131e55486770e2a1e52262c841039d130e7aa84bb1ead0f567a68f4f07aa28fc55544c185ae0754400886e897f2aa43e5870b0f3112f63d58794897324a449181d4896b128418b4461954a0c1423084a795d60522251c75d1575126640a83ed092f27144e58aba88f733cc68444739a8607e46a2447192f2253219dcaa70c9a0cea237c5790e81116e329845a88db2cec300446b92062aaa234caad07a2116421a422384462aa2211c423157111965538a530c9a1cec3a1857f0286116a231caa5029a2bb40a3445b94a60b6422bc9bb16d626fa226c44d1559114e2f185ed0bad106e453841a889b10ac592842e886b10ac55641e79e6e079c79c434795f2088a088c111068d0dee554825506f510c61e28480884339b41ad8e6e883b3c0478189d113a6075220dc60b130d10660ea88091205105e5158b651461104e1c28b190701104671f8e54881f3ad40f08eb687ff3d641ff44098e8a2a9a203c3c508f1101655485b514f61e621dcc3b91ec50ffe1dc8f6087cb0f9455543f98b52175a1fbca7515150fd65258a4515750fce0b6816f10cd0896554822515ea08821f8c7ab0b4e175a1f7ca7714961f4454543ed93722ddc4de43eb8b46155a1f4c49302f611f21f2c31b160e0c721f1c1d505ae20e4400886c87bb2a9422f814687af3c0420e8f0287ab3d342518f4e87a721a45b788668783249455d43b99eba07a47af43b79082234440087fe876b1c5c38a81ce87670b645134377919e0dda1d6c79716ca1e721d4c89513b221aa1d1c5f7169617e21d0c7110e1e073a1becb1d07050dee554818f04410dde46681ce829b0534552436d8306) (ReplayFast.packedGroup 6 0xe0a372cd211a6d1b8e4358b6710d91b86556845908691b7e3a686228dbb1d342be86228ad302d41cb83868a17142c0354419828604e4313416b955605ac166856908311b6e28a86070bb51b6616681d5101217c236bcaad0886135a36ac6050af617f210ac44304291b463688aac8da7258428c856b0f6e1752368c45f08691b3e30285650bb1155e2ab8aa68d9b11dc2598aa68d9702bc05981cc8d931e9435a879e8d8f27bc21746c58326064432246c38c9a189a093c12115ca049a360caab05020d5418f416785ae1d640b346bf955e12cc1f445018ac214041f746bd898e2d6c30746bb8312061c32246b98a1e01aa35bc25504551ad633c8677039d1446288806a8d1b0be4057868c8d6703842e546b18b7e1e9c302856512ae1762357c10f022e17f2356c5670c0a1762347c1d505ae20544464573888210b22abc5790e9a10262048b570c45057e05a868e82b305640af830683db15cc2ab41eb954e07ac56c81ec894f2a9425381468aef0f1c2bb46ab94a62a9a354caab0d361a5403f83e48d4f00f4059803287d30fa455746a58f962a9a351caaf096611dc350c1930322073213bc27f04ed1a7e3e087a10c1d1a6e0a78153060d1a6607b85ca8d2f1144076811e8d2b053c0a981d08d27020c18b4691891a120a347c255047208aa346c09300ee13aa344c247046212fa022c04502a6048a340c44109a1193e2db85908c8b0afc16081cc82cf0d843a982d682cb059c0b289b685ff39ec73e84211cc2390c72641fb92aa07ec3dc82fe85470a8c731463f9c92398a31dce491cb918de70e8e32847f08fc70346359be6381a2a1cdf31c1914fe2a1853e8c6735246af46319a923592317c41b1a65154e68e8d328a8b347469c429b85363422145c28b19c915066648ce48a770a2c66f45379992337a151c2a30c7e392a151c2950c7638d214ac26d0aa6387a136c23f0a82382211fc23f04da0a541518db0847f08fc6fa426d8a6e09b431b8d768a6f14b431a8d608a5b13243198d4a8993106c3188d348837106c3178d1e88370a6c2a28d0a85370a4c29d8cf485270a2c14d8ce085170a4c1458cca85bf25740f0841a85bb0b7c44f88a505ba14b21f5c8cf0abe0764382858107d5116e06380a908b512463f1864488cf27dc34043d594fe275a028c46700a1099e264826680bb132402e4205840a193a127c20518aa093c29b8c6a85270814149849118ad079e0f383d48c93079c32446418c821922342ceff1e211a0e77e8f108cfb3bfc787467b9dfa3c3a33aced51dd519ce76a8ee88ce33a4c155466f9cd63a02336ce691d0119ae7358e7e8cd339a473f46679c7e395a332ce131c51198e70a8e288cc33854715465f853e37fa114cd6b045119766b682288cb735046aa46599a7e355232bcd411aad195668a8d288017002c6804651801633fa327cc55052508163278205185d193e6158c4284f33d9c13c42a19eca09e214ccf671ed509ce7b28f6a845b08b4674426b845a339a005c22d001633aa11bc26b199908b6327827305420a6411b822d1929193e1358cd28c9709ac66742799ed209e21dccf5b07710f567a583d48c933d241ea45719e8e15c2321cf450ae1079e79081e68c833c7c0f345219e3a148229ecf1b0a410ab678b82ac85573a9415542a59d460a92207cea1081e14f4757440f881e3af231fce310c77386c2a9ce050a8308fc6f8429f9b760a7a14ecdb705390a5e6d982968a7f36bc14a423f854614fc2a08dad047e370a2a0c5411bad14fe29f8de4845335f4114428d9af60a32138cd7904e1150e6ba826c854718dc15185431ae6154c6c145438a86364231bcd5d0c6b351c319cd310c63346c317cd070a8b33c429dccdd05370a2c663429398d2093a145c5370a760a6c1498c8918ce0a2a29dccb7197114de6298491985630fa103cbbb040d0ac65dc820684f30ac413c853b1ee909e613c8f7c85630ac4248853b1ee5124613c8f7a83cf079c79a84911e55079e0f38f3e8a43148479984911e5114860f38f3c855b0ab479884911e4d0ab60f38f3a85570aac29e8eb28557103c76042a5854a14f475842a5881e3afa14fc29f054a08fc6e742a58a82377a14fc53f1bd90a7614e829f047e372a14fc5411bb90a7629f8dea852f0a5c14e823f1b8d0a762a08dda852f14fc6f44295852a0a5c11f8dc4852f15046ec42958a7e379a114c229052a154c6c542958a863662146c2ad051a154c6c4428d8a86365a138c2ab04e2154c6c342718a863652136c2a504da154c6c2426d8a86364a135c26b053e08dc647829684d732dc65e424f849e0a7414a828d1915093e65b8cba840f09c429b820704da093c13585448a3b3cb44f78f2e8a0b1d243a6874f0e96147440a81d50a4a221c282852085d7001c17540dd83b603dc06e455d846203b40dc454d9cda39bc279854c8a0f2054283455783b215742ab406f83b201dc037462d930624ec1c3450383b2140a218caaf091a10c2315c1d9012601ba275c1d909d5133e0ed80f901b913362d684ce876f00041db43ef83b20faa19ac3bd0669002600483ee87ef00241fb42658406099213ac2751559111e2eb8b410bb902361cc81fb088e1332039c073011a1002314c12115c6048a1d6c3ad155102ae0ee80aa88ff11fc557447788ee2aba240c481155d189e3a18aa68c4b))) (q (ReplayFast.packedGroup 6 0x2c7c23f488f92f217da3b0c5af0abe1bdc3b04031836600c40dc4881954e34b42b68d371a991f9605b86448ddf197c6b38665051a104414e86691bf6192c70786731c4a19ec71d86411ca20ee473287e51cf60ffc7478643054a14f440886ee90ff010c0a9812889c328f427044dd8fc61d120f9c1f309b921f646388cb039d1d8646585830b2115566a18d450aaa1d8455d45519aa615446968d3689bf0b9425984de90f71edc43c450d8a1a01aa3b9c7730ea6075243cc9570a32175a211cf011e06107c211412184720482419c2d9106520de21281d113a220da43ace7b1e163a3c77c82a510cf2044772485f960a0c6a42ecaab0502215a42dcaa90b862132030c1250046018242bcaab063e2b4c18c44bd95521ad425e484d8176029c4268aa890ab1f2c2a4484f8f4e15ac2ea484d8f4a1ad42f9484b8e16294c519484980060d8c0e8484181ca06ca41bc00303a920d612181b2807f00fc06e86aa868314641a0483394a228ca418c24701c2008a417c5c3067120b62a78e209057294c2cd4797955202d43cb482992c2259c55582e1071116f617080b5075e16f2278c60509e114be5578a530a5d209e2fd8b450bfd20960d98063036d101e557848d080d208e07687ff8082047a1d9caaf14a60eca3f3cc5101d51e1624787848f8f0ad4389473f8b7619e42958510862b2aac39f83148ef72aac04187ff09421cfe58b831683bf077c0ea46f192ba259455d4671955628f43e34615850a1fac30a451d8a3a1dea158c51d0fce1cfc7138e3b1c421bc211bc2b119b62a946628767046e338c67b45f98a3a17e2325c7e70ce10ab628e82ac881f1f9c207453f8562192a296c73d0a7d0a5e39e8296840f0ac4103852d1ac90a7639e829c8cbf1cf432f426b856209aa40ec2b1046d0a2e10382b1051508b6158822c84db0ac439e820704d908fe10382b10e7a08fa317c2b1040e18ba264c2b1040e132214ac20705621cf414a8e328a77081c158853a902f081c158852d1abd0a6e158820705350a4e1588207052503ae158820701d5106e1588207083634e232ac00b0ca90a8e158873d040e0a8a320c51d0c81079e28e81e68c93147432445218a3a148229ec51d0a7919d639f86748ce71cfc33942a58fce0a92155c7e71d2a0aaa409c73f1d99204639f8ed08b5b16b42d881ce901b25942e24285901a0a1455540fb81f6172a011c11f00460492407caab05060e4c170831690172aa45568441055e088c21680b7017215da403c4731aa1201611c811e8e9f206c3a748039182230c0e74697808e090c34b480195560b8418383e485bb385c16e8e1889c3254c27043659a8608446a2435d86ba0d9455c47ff9556020c25083148ffb2abc3858a550b3509ee1cb827a8ff72aa411982228ff32aac1cb83e48fef31943068c628feb309c2d58c288edf2aac72284210edd1e4e554870b155212fc3e58b5b0f251fce5548255044d1fc62168b29085d1fbe42387ed92e625323acc4a10eb118863108b5f0a9108163e5870904091fae41c883d039d1fa605a823304451946157839b06fb0df41c2400b856219440058cd90ecd002e135800a8e7f2ab476183cb1d890ac664280ef190d081e103851b05611cf639e873f15551f9e74c89671d2d1f967b682788db31b6455547e3807a110c3f0c0ed023d1f7e5108a15136d1f7605a871287170eac1c547db954e15e427e85490a560c223ecc7690d8207423ebc801102218523ccc799137d16f61cb838a8b7316e42de81ce8dbb1b7455347d5807a00ca3e9c5fd020617da3e7c6070a2a1b6c59f85d68dbf2a9c2bc86de8f9318243058aba8f8f2aac40684e18ad613823e1c0850ad60f92271c1d50a4a138a029c6050af217f201bc03700a600ca3dec3af13060b5c39c868e8f77116421b47b990de21c428d8445023d0fbe2bf83ee8f671edc28c83508f5f14941d1479d808200ca1d1c58507451e6e4c0825712e2132e265854680e3023c038479982d226da242c4a9090a120a3cbcaa904720cfa3cacaad0f1b110c216478b85720ebc293406780ce0742399c2d70e651bc671b8e531cca1bc23c3caa714a61cba398c73110e11e1625884828eff2aa412a82208ef73bec34285f90eef3c2c78683d71dda3bd23acc0830eb11dce6a1875b1a891dc624d86108edf39343b6ce611ced11be55382d70a4611ba127c2d7111908162bf854881d70814075824e8ed737dc7054769955601fc1ac83e48ecf33b40ab8cee8ecb39b41b48e6e824f074434a8043024d1d8e7708ef48ebf09cc150475d9a3234823acc0ed03651d5e24784828ea7350c3af8d4489b339b426c8e6e8ea303b420141358c4604d42a4474f900a18523a3c18b031a07323a2c17f030207323a1c525110d1d0628b89dd0dc51cfe6d482851b551cf66d4880d1b5518e631c85c68e7729542c28241026a188a39cc9830a4a0b8a378c66f05fe19c47478673054a1bc2392c7490e491cce0ea832710121cc659b886e8e5f2a9c3a586c28e53075416687279026243a392c74f15751c8e728871b9cca39ea038c0710b911c6673d8e8e8da32ab415c86d08133026455c471585ae0754409888c8e270e5c1c146f18cf63b442fc86ef9dca1bb677c8f0a8bf3190429e83b90c8609cc1ff82a0820b041408485f88dd71d340ea46e984b62ae2373c3871622) (q (ReplayFast.packedGroup 6 0x227c0ea49c384a20cfa3afc4211c851cde39b8735136d148673088a31cee219c01c8ef91dc23c2c77a86491e0e0ee4290875f0c87190c1ff48ff892e13c247ec4a507f91fd62b586d313fe047a377c247046217ca11fc9c30fea30f462887f7047d130e47e84c30ddd1476261851c805b270c3fa802c845323f42618228856323f426182b08bf3130c2fc463791fa18da103c7f51386081a333c8fd0ccd104647e841085171fd4145462f8fea270c31744c98fea270c264453b8fea14ea40bc7f51386205a14dc7f513860a6a075c7f501d511ee4e1847a8837270c3fa841a8cab270c32a400b9386002c68a8d2a854723f44e187f511fe0a8a1dcc4c307710ffe26183fe942323f471b4a0d93863442502c9c31a19280e47e8e3a940308f40a8812493ff258428d85d493fb20543478b3b111127ee3e584f113f311b42fe49f792fa149438a49f592fa14ac44144fb903e2702174c4fb05d20d824f9c5a709e2177a375c74b0dd51b5607185ca852b03b424783fc813b169c4be86d509c50266200809907fa0274200426d938623f43fa826d0c6e210c14a415f8e8e057a4f8c4731a5924466a78d190aa5147e17289108413082455c450b8a3e142a318c63104e127b6228811e923b039448e48af955e22ec45749e981da2472421c8431c05130e2618f5514be3d5a261c4c3154d056e69e855082b305640ad81fc93cf176459a85dc93bb2abc2cf85c507e90836108820d03a1275e0c1865a9397038c34c49c59556202427c49c39a0605f46824807955a112c216470d954e34bc69d8806830b2abc24682ed08f105f60c28aa90e1a05f4553439b816a0e6c1c149b5955e0bdc25984768dfb2abc176840688ef2abc37e8476936703fc0f549b1896626524d7c577085921e64338ef8908b211442381ce8f6b1f243da8878935b18cc29649ab902a22224d4c34d15b20d3a4bbc3c5091e1d421d2c3a512ed269e074812293471114217499f955a0f142b940dd81ca0372149c7f518a21fdc14947e78fea1f9a48dcd231a6e246a4cdc8131c1d13e655589610ad613e24cbc48d078a101c57d84808ea3110c3a843e989660b941f44345839a024c1a24995878a0bdc3ab46fd964e11f237dc6fb0dfa073a4c8c3c50cb5263e55683c50dad26362c2890e930f112c217498587220e124bdcaa904622aa40c1822292ef2aac141877a91ab0e3c46a4933807a047a0efc3631266077a4b6c2711a9a358a4b4c76f0071258e0ba822689c31384555428d81c60ff2138c8ff04e108a647f86571a7a08a46a8865f1ace19941468411102619a470781b71c4a19ec71d88c50bf114b647f852c92b323fc146465d91fe19724a2c8ff045109b647f826c847f23fc11f429591fe0a524a0c5a912ae25320efc1df03a124fe2bb8441086d1476207851d1db23b82245caa904aa0882243c487091600d2377c8ff1a4e195c69d82290eba1bba49dc2310d6d24de52986530f3124d64b085190ba924b65578a3d116e168a495c2b91253117c226430d955e22ec186492781da08c43a2807b036524965578a7b1192166a3aecd510aa215b43ae492385ae0c9c28b86e2923f123c25782f70306120a48ec4a103650f2e1e58aac914b385c4528e18923711cc6a649199e023c0c4e988fa83e307dc0f88ab88e071c0c38281ce922b194c2e3491185f6166a481c3a316661ab2480c6170c3a107247fcd71048e35ba116c22d19b6338a47ece2f05f638b247dcf01106e3c0a47cc083048606cc475caf303611a96101822b044a05d435240ab8b6e16ec0e7403582aa054455c402f929220fc1c1402b805e00d401580aa918b39447858e651df239ec4518866854f0b841d782a6868f2aa405a823915520d1c19f42a7854e2312472caa904621d1411146b782ea1ada471c7cb0b4e17f246ec20304aa188a46dc5a70f3d236673b8e790ab2396431d43c1923a0f0246bc0ed07f523561cc8ab8918f2aa411980b5044523161c98388917f02d432843a38ace18142ed416392fa0e8a0adc15b02c60c1a45ec23109d920466a1820d1a890c76555831d15ae0c7a263c7cb098d196e557848f08fd195e32d86571a86351469d8d2f15fe34b23cdc95111762532089c5d70226175239ec183045519d653d8222899f039426746738a4a1e6a155c2ab0ce90a5e155867284e309c414b426b84d633ea116c22d19f919d64088674881f2044773429f881e39cc746429d853a1cf414f8e00916b0a746fe4813853a37ea207c40f10250a9674882a4914302dc4504693846602d435b404b95561284349403f809600fa3a7c8390e9d1cee39d8aa68e730ebc39c47018b4e1f0430485fa8d9b1bfc55787010de61b3234fc69f1551158e37e85630c9d15ce55682af0ae520de2138836816302c43ea48b1831a02dc17c862a840b081455346bd8d7a2aa22a0c53f0a8118863108aa68b2f29442cb48af947a1652456c2d71157145443748a9836203b2453c4410859228e74782a480b3016401948a181720732325c8b7155d0f361e683cf039906de3258672805b0a4c14d847b0ece3362015c02b005a06da01dce770073204c745840e806b00d401d81b6805f00bc01c81b6913b176459985da91371f2c3cf47078e121c1c0e747199cca1c6415248999c2e226470c48439c2e2c5470c44c59086131223fcaaf08f2) (ReplayFast.packedGroup 6 0x2bd61a8851513f92bce53d847095e30f14221829487170e441c54a6d953629b250cc2971cc219ec50c4aed907e10b2574caa70de61c7c20441e5825a04cc0f246b38b56091c4f340e181c21aca1ecc3db07b22ba2575c57f0bed2ba655488a112f52b9e4bc87cb0aae2a82238c5bf08e12a8616b868f0a4a0b8a4b1ce7705490386070812d0249201e15788068e5b2aa412a89628347068c0cf87f48e4722d470746eb9c4a1c8a2f8c5670be113ee37986eb0e590a8652884fa84e709cc150410592fa16143e5890f059a04145504ae59bee22064408a7e95c72584287884e958703ac29b4ab39c1e29ce712895894bf399c31f8a72943317e473b8ac31e1528364cb8e64940b3464690854513ad280e7338e7a8a87150c2a78ab0855b3c1c15649b19a3213244d689f1102d08266a18d450a7208222cecaa9046216745594927802a0034493482992ae20a232ec83d0b4a2862267c3c302fe133a14ec65d053925164a2829c8cbf197432f43b9928a197a14cc3b9053109ce1dc82728ccf280c33349979406394a4acca031ca109ae1358a0c845b08b4506492b9ad2256248fccf9140912ee52f84bb154d130e00584c28b0f0e5c2c343cd82f60f3226dc4db1e01131e2638aa886d30da4554491b932e2aba1f4c3e9155d24460bd89b08e7f0efc48f461592562ab2067c3cb0865032e06580cf0c291bde1de84430f751a4e0ba86928ae315c455444f7879e13da134c55f0ded015641e873e807f015401f405b8a62016a077c0ef04d10ffe1ff89108ebf1d7c3b7463392362442296c6330a592b860a98528952739347338e7b0c7e2a4a539ce7b1cee29ca56fc65310a928ae5158f0290ab2a9c2c2885493c7123c23c44918922278a3e9c7cb0fa5205e40b852c95372a6c7804add93923c0a3cfc6f30f3d23166a6863089b73c0c20e89011392136a1ffc3ff123509c633d8e250bf2280c4624207840e09c237acaa70ca61bd43124a6d9cf629b24b1caa90462258a56dc0f3039d2b6655482310306089a2d0c57b0b411bb633d86ec8be3245c2f84ad788f61512319c62f08e618ca54ac8a315292b5640f89f48e47280c39188a28edb1db41524acb824a2b340914237846e2812513ca27144528467118a108ae3169c3e5836887ff2b2c6a642ad83ce0ab41dc857105320ffc13c47d78fae073a244c44f09120e741268610898f02ac26345638afe158a47dc8fb04512b4e2ab872f03a92b465a281fe88ef297c52984769507153c5414477955e0bdc23b4acf8f92279a565c56d1a5d2296452852c8a533c04781841d084e10942944ac9883a2a0a0b4c81502d22702351cc3d198a31443fb802c80bf2abc17b89b50d46064c02f4ac7881e3be2282c72512e21412452ca910c650b767808f0313a6109c16e489f9c2e3864452889e958b14944134ac39df20a944334107820e175241bc9d3106d2a7e6628aa519b61d9c54f482d905a2842560ce0b15612afe3a2822a93db03b4227849d07f9275e48884731a990d9e4a2865f15050d7e7368e6f06be0d9c55c42b19c06153c1584047808e27b20b7c9d7155d05a60b78168957b359c4ac43698de61e9c30741df86d2077a236c05309e211b255bccf714090d1612e8344956b1d1451f4a85950a14b2559c8a104452ac67108a1095472abc52983a105e92a862928884953f14dc23d45878106161a54ec1870312073249cc049008e21a2482c939123123664b088d8823304644824a9b94623c0a549c8a31cee2a4a536c8a314d921d672c82dd109238943348a03036e394433d8e6510e92a6623d8d22952f31443fb841a952b0aac549c0390a392a4623d8552951f39b4737876503bd2a3632689d308ad18062bc8600879b12cc1e641df9272077a545c55313592a267108a111c992a1e22882c9023d1dce52180050ee52a166968aa7187a31441ae87f7102e18cc2b68d189507396469d875d1ace25644098d371a9a198c7078d631c4a09c45018df70cce0ac670582b09223348c488487590ea17e2411c2311045244669688811a6e244227ace6100750a261a7834b051213d253fcd6304e10d7661e8c510fee18ba047c35d011e0d323fac7a70fe90f361e6875694e70a5c1528a6d8cf6219c376c6ed0bf128c6212842703a1236616b8a308ebf393c73088d90ebe39da035c0ab039e14ac0354a6b954e1f2c3ed85b703d913de0c889ca85d313dc17449b98c9a274c4dc4a698b02158a533c09f157129961ce86108c6b18d431b498587562612531caaf05da265a530c97d0b0a17f252dc0e50b95144e2898607088d0b1617b82c494b3141c0ea4107820e1762527c17d0e16088c1188aa8949b01043ce81370245292e4c180529493091c11884d4948f02e43a24a45955205d43f9497f8eca07441b1ce6d06c639ba2cec187147d14d64bf859c80a7014c27145219c0637e429a8e0b140620b4728852089a7134c4a648499cda39bc3b2884909b10fbe2b083ee82d305a4511460181b2035c27886011676014a521cd43041a3512520c64d03a914867328a111cf639342904a3f81c2172a518c6e30a2a0c9a517c0ed11f9227617082b28bb722742ed851b023d27f64fe81d4900b038c4024a2d9cda0d7c7374a2b9392273c55d4a298b66143c2ea4a278e5e11ba511c8891676223250cc52b0d711bde37b83ee913f)))) (q (q (ReplayFast.packedGroup 6 0x3d0408288bb116e3964106858f14e229dc76c844314ca03b478a8e831182230c17d8a5308be380c776870b0ece331440e822d0016153c0228aa508be153c4f78a0d154e11646968aaf1e82041445d88b71cb208342c78ed90886299478a8e8305f6380c776870b0ece331440e822d001615b432c808f08520f2404c844301da2c0c1188791114204cc3fa84dd045502666ac82dd12c21f9c2a08ab71a4e34ec6a88abd053a02644b08aa70e16169c4278ae30f9e1f2c2ab885310c611944fe40999bde1a8c3e585570b4e1f3c6918ac8811f2a9c2b6845f0a9e3b6422180ed1402299478a8e591c061164776845d08aa1c2c3b38cc5103a08b400589ef0ae627b41fe8099085a2bb46f784a1034e06bc51683ab102e390c0708d590c8a31443e5855701d62a7c3c382d70a82288c55b88211a4e348c04788fa808b34646928d3b0cae078421483c9084a356416e87e70a822adc3ae8abd053a19942008767198a1f9c2a08ab71d060114351823e880337bc4098e0f1c4a199c2008e03198a20741168d251a761d7455e8def1026383c72c8eed162e1a8c780863314fe2a52200c5890d46260c3e586330aa61f6c53f8df7152a150c5338f0083c3331440e822d0016349432b8d2d1a76117c2a78ed9088603b45008a651e2a3a0c701845d08b21d9c2b989ed07fa100404c842d1bde12840f08a2d102e390c6ac83b90cca1f9c20885410cd22adc0db8b14884b0bec553870b13de2c0c11887910f062284099858904561d140eb880308ca24dc52542dd888603b412186cb023e03241be420d9db2110c0768a0114ca3c54741845f1c061164776845d0ece331440e822d00160f2c50b84d10ae627b41fe84010132205c6f784a1113228b46ac8e430ae234646928d3b0cae0ee43f386650a82104455b8669098634843ae81b71e0634dc55e88131c1e38944ac8e651cf6228c28e80391cee39847268ab11c1637dc53f8d4d0ea620da082caa508b22a9c5578a5313de283422f820d103e0b74552845908be083440f8aa7155e294c4f78a0d088603b41e584011372041216ec2630c9a0412106ccc5103a08b40058aa508b22a9c5578a5313de2834385844315f229ec53282dd0c6e346469286571a5a34ec22f854f1bde3a0c5388a7701da280476c8f151c06117422a8f410ece39641068cc5103a08b40058aa508b22a9c5578a0d08862be453d8a6505ba18dc68c8d250cae34b469d845f0a9e37bc7418a7114ee03b45008ed91e2a380c22e8f410ece0f2c26889ed07fa100404c84a103c228b472188171ab20ee433284110cd206dc58a8ab70fce1502106c5a30e9e129447e83fb08520f24283820d1ab20ee4332842512c21f9c2a08ab71a421d7455e88131c1e38943338b170b5a2a9c4c18a6b0f96169c02980d30f3116b620983811c8609744ac81d7006e399433781b70b5a109c4e98a3112fe077458a81d505ae169c27889710db6239c2e645ad954e2abc5298eed0e163d0478189bf08b62a0c0e785ad1a8a1cd428147998c9a1e6258bc54f1c06331440e822d0016349432b8def0772199469d875d157a204c7078e250cce396477685c10d461f2c2a986330c0229fc6fb8a950a86299e78189ad106f0d9441b4425879203b412187e30d9626142bb837d00ee0e7453381b0841b110c0768aa708b2294c3858b0304621de43c887831142054c0998137023e08ac3a281d70d4e27fc04285610362073c22d8653084a08343134b159dda34b45538d210eba34dc55e88131c1e38944ac8e651cf6228c28e886700723be473b86851cc217e47268f0b15623c0c70589c91bee15544b648178582110c58182310e8a04cc07087e5045518de5578a0d154e2a94529870b08862be453d80ed1402117451e86370b46090c3f183cb024a27b41fe8099025a069c1d58391147e1b2c12e838685bb2a9c5578aa508b2294c4f78a0d0e16110c07685730796168c25283fb08be0b7472c82a1103e274c08242dd954a2a9c5578a53141a1c2c2218af914f629942b983c90796168c51e8d191e2a3d046968b151ab21d9c66286970fce150455b844301da0114741845f08b21a8c11fc63314fe336c40e822d1a4a34ec61e87e70a822adc69085510016195c55e829d1c06153c33288b51c1e389433387f718a23b6477688171bf2382c15882dd15360d9411f4b1588862c0c1188823114204cc589c745045500765578a7b115d006e00d8019003a049a588c13316052c3e7128666941b28345524b0d987a31441ae87f7135a15b44d84a118742046c12042dd9db23bb450889971cca19bc17f82dc961737e41584a959bde153c6fb8e250cce0ac2506caa904622ab42218b0914ca04cc19f8a470495150e72c8def152a150c506866c9613110c5814a959bde150c31a89970ebe399417f8a94960708c45814a839c0634b45538def15052c1e1e286d6960b152458286268c6b380c2a78634960b043c3cc4b0381da0492580c48f030611e257fc70b0b452bf655786f912592bee12187e08f3326fc3cc841903a918de5578a3d0b460f2c4c4898b07fa16b40d787f485bb06dc45188670a3a3be401c86850ebe17e431b82dd1e1526be32882af015e02cc4d74af9955e1c2c529858f0b2a0f2c5174af7955208e43f188e494cb0afc1e3842c893b1d7c01c4299893a299213cc29904f1) (q (ReplayFast.packedGroup 6 0x110c0768a011db22bec12182490fc603140218125036606c42778d2d18a203ac54f8a050aa629fc6fb8e0b1562083405180a50a72027c10580a1084626b41fd8e6d0c6a0a047278210828730f43f38a9f140a29fc6fb8e0b1562050c2a78e03103a08b46718ab71a4e34646908d3d0aa22af44098e0f1c4a265c7338e4f0c6a31443fb89b08287050c6288aa50ece331466d87f71361050e2a78e031c162ac44cb866f036e25846f78eed0c6a150c2ac8e7b1526228c721886711ee3be434285f91e16169c35686db083903c65528aad08862c5430a8767198a207466d8ce3156e28f478a80f114fe28143f38a9e81e3153c7018cc5103a08b4552876719b6338c55b8d27147a34646908d3d0aa2002c32b8def0cbe199455e88131c1e38943338ed9146a3a0c6fb8e0b1562265c3ff8f011e061d3c4e9842712c220d44b08f011e06274c3a7854f1c0637bc662881d045a2a943b38cdb19c62adc6938a3d1a32348469e8551157a204c7078e25132e002c32b865f0cca199c2218ed916e23a0c2ac881f0cd606dc078881f12c23c0c78089d316e228d447488f7121e0b840a1830f0b8217642ea851509b50c3e04a88f312c2110c2098387107e0b041878311145e15dc2758aa70afa22b420e40f19c862a4c31a80f1121e239c470891704a60b3416b861d0a2a21bc2ef85d3107e170457d80c9070920d672c88490cd239940db8e7b1146147401c8e771cc2393472188f702861f242d385d88fff153c7018def198a20741168aa50ece336c6718ab71a4e28f468c8d211a7a154455e88131c1e38946fb8e0b1562265c00586570cbe19943338eed1db22dc474184090ab2207c33581b70cf617e47858ef910ce228c73d8e671c9a393c721863511d203c4487477182720b32158ce590561185e5568b090462110c53287e3016a1d1441a822b00ee04cc3b8434d80ee20d2108ce4314bd08361d883ab0069050e2218afb017e09ea078c7e7153e161423d409792c22dc43518aad0886299451e80ed094a1e44118811f0a3627fc58b808511e206cc0ba8745154e075c3ff81cf07a6066c22d406d89de1d141064029954a0f545568a7b0c2a2dc42218b150d46153c7768e03198a2074116876719b6338c55b8d27147a34646908d3d0aa203b45078f411db2281c5058e831e2a2d940058657005225843f38a9f140a24ac14e8665012e2a941ea80290c1201b204bc629023e053c0a981570462356453f88b51c1e3894333860912fa1f042d3861b0bae1764524842501e223dc2b08529039e390c204811b10ea050c22b406d8a3625842d385d68053260c5568a7b0886299451e80ed140e12945b2869715f6090c3f1804309da04940ab8217004e0744018807d09de06c455382110f7e186c2f38622804f28f41218983088603b4252808900da025c517857700ee06cc014802712fa0d3210bc7e30486110c076840307f60f242bb82850d9601dc0d980290702085c41f87b887ab260c556844314ca2c5451e80ed140e282c51a84a514ee29c45b78891112a0d8443b8873136e2be409c82d703ba0f540a980230246090c4b085670c2e146c2e943d59462100c4ea83fb07920f5414289e113be2c6457d82430fc61b2c49c8577042e01dc01481b2963325842b386170b4e176258bc96109991b8655683bd099e191437049b98aee26e23aac75502cd2c5655683bd08b210ca581cdef0c692be65058a0713812b9e324864304e5297e4ac866b14bd2b8e03d85c891531e9c2508081048e22a2415caaf0e1620aa56fc24701da047a56ec70b0b350e0e365839705c20e0a492caaf14a224923fdcaa903021fea564c17d0ff51f8e12187e280af054c02b84a695172aa445087470915269e183869b134d27c640f897d11051dc62bb8574889f113c3b8483788862ab2264c291106d11ee68c8aa71a5e11cc54542078fce14fc6718ab70a6e11ec5028d190992081c4f886309567170405a83ac85330ae414c479f8b7e1e7a39cc6b50e7129ae4b085190ba5295e628853a847b08f409442998da2117c592842e849310fc1248298906b03b441a49bf955e0b644df491585b224523cfc7cb0f3d023624f808c91b71f2c38588da8f5b1044334453594ae14d22e2c7ad0b89299e36583828dd309443744a398e4a189a0b5ca3d02d51c1e553870710a928b62c28aa6861b2abc37f8a7b061927b655786ff03e728f431b402b83e600ac0e849bf94a20bd206ec17701b926e60e684ef01b9257e4b0851907a5236e3d588da91fb31444d848fb8406095444c45c592be29c451c85c491331eac2d383ac906f07a455d48178ad60d02105c20f041607423a9c767156d1bee78a853c805701f401544ad895a2ae2199c17b09660cca2f9c7a50df617ca100c7cb0401191e32386388e9f2b7478047398dfe1e942cc46eb912e1ce2351c9890e9d18de2ca8b770b2516662f98b4f0b3118ce3d385b50be5183654f86328b5b35344954587808a2ab226ecaa714ba2b7a261c813156512764338e0f0dd505960b281ce884b145430385d68813396454a44018b622b8a066c60d01990e462048aa685bb1614311404595e2011211fc7cb00a508366ac8a8283c312243658ab9034f0e441d58386820b127428e409990762a9c3798ae6808b0114556408f8942161a022caaf141a2a9c55284591a5a) (ReplayFast.packedGroup 6 0x2144b38316858705d407286988563255c3e74263955e1be452982da84af03c453f41b588ae26dc0da825393ca2aea127c2470f56008a10bc0ff0409084655588bb09c10836221828c841703fc3ef42078f9a0bca0fbc14901fe129c0f7caa70f96188202bcaa508be015a0f0c0ed09d106f641d879a83530e9c22741a3888620120bcc83b124505ce555885f0631050e690870d1a7a1d7208cc44301da1a5456540f18fce14fc6718ab71a46106c1ff820681ab3c2c062c53d15cd0286556844314c9027e5568455087a10ba03fcf0b1026127477c406d88aa10ba013c897115500660138aa5155a2d942218b1500323d041e28a1b142628742ba89ef15e20a142d3807f154a00647a08aad088629ec1e2857508ba11542168a6501da2b2c500812d00d901fe4b0807f12c225dc4888507154e1094047c7cb0f32075203fc56702321762036c2f7078a1aec51f848503c1006676c8018808b04341c8402992621f2200fc0d50a2a27ca00ccaa5155a110c53b8a71008a00647808f030e9e273c00f88970a4a095c0768443154a2b2c0ab854700922bea00fc52901da03c200ccaa5155a29ec30a854f1c061d9c662881d19b6338c55b822d1a4e002c32b8045088626bc6f78a650142031433288131c1e3894556844300522a9453d8045135e396458a8eed0c2a29947418f150cce023c3b28669036e19ec2fc8f0b1df2219c4518e7b1cca25647218def198a2074116800b154a1d9c66d8ce3156e349c32b82e118a203ac54f8d231a7a154432f807f003e00642218e8301da280412182490fc612841b28acb02aa01b405a80af1ab226e4541406d84f6069c1d88ab9041601b40de408f808a00a472c8aa5155a110c58a8eed14f63a0c78a809f12b2390c5528aad088603b4565814f02a61a54140808e813f2a94732866f036e027c0768aca81e3054c56540c587720a746ac870d0eba34ec3498d2c81432a94662881d045a1d9c66d8ce3156e349c3f180a11ab22af4386875d1a7634b4052c68d13710286662881d045a2a943b38cdb19c62adc6938693154e34b469d8c510eba03ac306892a813f053c0a9897f14d901162d38961084a027c662881d045a2a943b38cdb19c62adc6938c3d0fce2a7c6918d3d0aa225840768029155a29ec30a854f08862c547768e0314ca009c7418f150016195c20e87f718a22a5c4eb892b053a199405088b51c1e38942048667055e15cc4c382b10d8e13441e48df9008a22846ac89b10fea068c42781a90ad6146c43188530246288c57a8133025a20540f584fb14a6193409e8456808b117422a82af14020df452682c9058623540e68123008a07dc255809302f204cc09681ee814728ac78040a1987a2a943b38cdb198a29fc1038d5904621fd204fc9610b4e1ab2014c09f154a29c453b8b65155a009c2218615162a299445b8a51008610b4160857513de00a204fc8b714a2207c48b809792fa15ec4874029916e29440218aed103e25f44fa8a2300522a8416c889503b216040e6890f01ba094c3e0833a80870f2c1e285a28053207c52885a304c60a841e2813915da093a013caa5155a29ec78a8a7714e21d9c662881d19b6338c55b8a3d16e2283c5058a071db23d042218615162a027c5528aad14f618542a78443162a3bb47018a65198a2074116876719b6338c55b8d27147a34646908d3d0aa2283c7a08ed9146a3a0c78a8a7714e2002c32b83d5005202840b98abb012e27944c18eed198a20741168aa50ece336c6718ab71a4e28f468c8d211a7a154422180ed141e3d0476c8a0b094a3a0c00586570d2e2bec12187e31bde085c02184ed0cbe009c4e48a43024e3c0c150806d0061025e61e87e7153e2814495829d0cca025c6ac8a7f116a383c71286670e9e31444be87f71cb226c458540a1954a0f544c18aad14f618542a78443162a3bb47018a65198a2074116876719b6338c55b8d27147a34646908d3d0aa203b45078f411db212947418f150016195c050869715f6090c3f18def042e010c02484ed024a197c01381570cca290c09381dd006213bc3a28d2d1ab234dc55e8d4d102629fc707897d167610242a3841c814300a45528aad14f618542a78443162a380c662881d045a1d9c66d8ce3156e349c51e8d191a4234f42a88a0f1e823a0c78a8a7714e2002c32b87e7153e2814495829d0cca25845b886a31dda380c51e80ed1db228d44be85a712e239642eb85d90d5a109455d851b0a1e23dc4738561083a18a408f81cf1c8639bc0a78231082235643348a7f036e22d433d8e0f0a422a5423d8875138e116a04fc09f155a110c58a8a3d01da28d42528a7714e21e44118811f0c2e025c4b0851b0f92175a04fcd59013e1a5c15786c70fce2a7c5028a7f12c230f477687f70b4e1ab4212841d0142207c13182a10146207c13182a1068604e44fb885308a5028e3b8890e8143153c701881d045a338c55b8d271a32348469e85510016195c55e829d0cca22d47078e250cce3a0c15888fd1bf1027e5528aad0c2a110c58a8a651d063c54078854f1c06331440e822d154a1d9c66d8ce3156e349c51e8d191a4234f42a8800b0cae37bc32f8665157a204c7078e250cce3bb476c84a50286153c7018cc5103a08b4552876719b6338c55b8d271a32348469e85510016195c32f8665157a204c7078e250cce))) (q (ReplayFast.packedGroup 6 0x152431382d90d56073a010c79506f2087c30e80210f2a087c0288055155a1f940ed80e50b9603fc03084450f3215d420a8aa50d3200fc102816480c3087c3ca8051155a1f942e080b5004203942e580ff00aa076c4018aab055e14643d5883f0432022c2e580ff00aa076c37f8aa50d3200fc553820500c2073c2918161089d022e48e88fd094202140dc89e7154a1814303869911562a9c03081cf0eb60f8a028c79500a2038c48a4051906e087c3ca8219024a245436a8aa5025a15d2010c79501160084028408b85722ab2043c9891036032a030caa70f9611dc3134021816a1e9c3ca83790d9a0dc405b8021043e170410c865b1262021c52d80ff00c215ac3f04061881222b4030872b0e3e13a455283cd0fea2a9c3e5862680c303943d389e70c12182c03040878f2a02dc3228aac80c3296c0308a5b01fe076c00487b300aa259455288ab0586133c3fa81cf05b22a9c40d81b51095018641b806080a302d405b87950042087c2e082190cb623f40288087043e12843ca8219155a1f9441b89e906260a32043c4a1043e196c3ca837106f2102445680870f562ab4584883701da1574032824f03a1021e25088fd016a1e5441f821f0b820864552891514b6039416187f5123a03fc0dc8aa7010a1f2c30089e70a921b0c2f385e30be50146555893100a203944914051836600c404280870fc2022c3d58051155a0abc3f28837106201342d14931894a123c27447e1926a27fc41b87e0924719145564915816e191455648fd816e1e54010870b155a2a9c15f89b9154923de2b289e691e727bc21948eb891a0b4a39bc55f0ba91aae40d8736882f0a4420b42178daa272c355821691d30a444ee48e1891a0b9425984828d57272c35548d5954e1c2c42a48b9850610aa414c3af105122b655582e10d8122ae16187f5042e296a27dc2d909f5168630289170b411b0e553875b0d850f3617b83cc914f00c4033489b914e2ab207dc0e501f5226624687d887ff23444698aa90d6a0ffa43bc7e7153d1ce639c8aa890eb0ef42ba40d59df219f406a41999106066444541e184fa0782439c98312f20e1a438c0e5002e2a742478030874b0e94555486d92fa0802169c4af05a5043e313810f0a91217e118811e908f0bb434841eb82ea07aa41ac745118d20962bb8572900f1b4c3db856b169629aa262c0a7098a1442402c5570e5e11bc4fe47ff954e02643e5872e8feb0b0c35547e983061fa23f7c70b113508ee11d86108f9325e441d89408f732aac1cb88008f3311144f78432832b065436a46dd8dba0b5a38ac6dd0e2903e616082bf0c8a03e42fc47858c8a0df21cdc2af07351dc61188abe8ebb110c58a475988aa117455c4743912e0b8a337c6ad086627bc4db45f9839a15dc36a40e9829e03a409445f7912e1d0a187ce4d1cce19bc0db867b061e17e22e1c20304aa28b42fb457d8442122c2be45b995560b84204447582fa11d22bec20302c62a9a27dca5109f62d842cd43c18afa0f0448740f3908e25cc55680f30a56207c44182b9089a220c22f8aa481e727bc079837f089903ce2e189730b72252c3ac80f30eba2a9c2c285f7040608923aecaa9154a095411247598a56185a2dcc8c912e6255c42380bb015216e44a6447588ea166a2e1ca7b1192170c4ab87ee8eab09fc4dc45118cf214420b7caaf078a05ba39ec90101451ae6118873c8d5b2ab422c83d108651a8e1428294801327ac00441bd92f206f2280c8c30a011a5e15785948c6f157c4f340099302002231ac55f039d113e22788708c67208440f89a8895b090c3ac44a9895212b2316c0e9029e2b2a30ec9e3155d185e41e86b88c1b169c2b389610c0a17fe28c87ab0bbd17ce16b82e28b9b173439245f18b9218ac55386530f96152a167c983059e0d0a2edc2470f4e088a135c26b19da08b440e8cc515de33ba2ecc44513bd10f605a843c8ba726bc55645c58e621ee220dc17b0f090a6e20d8aa881e30a6c078425781522452069c29b04ad007e069801e8813102455541c5838a1d522d1c7ab15bd0cce1998aae8b33226455445978c662aa22cac9871559164e2f88aaa8af729945564561900e2ab220bcaaf0b3e2dcc2c9424d882e2aba0d4c24d035115464ed85c481bb0f2406e45438b322aa229cc8c10d4514ce45c8a688a43259c31644fb8b2e2aba02fc05f155912de2ec82470bb5017e552837f057e0b0427d82c1057e017c16082bf09de12da27dcaa90e8e1dfa25bc2c1057e2a9425b8013137112de1bf883f09f61912255c4b7095600d227dc09314f625e42df879b0a662aaa201c3071351019e2018067024909be1488594846b03b4228826e811b08d404644ed955a0f1c2b944eb95ba2aba015c02b155512f62b084bc89d318dc55744e195560a0c25a407595521ad42f9402b892605ec5558083062e0c6c41280750055136e250827f03c108561e28214894f225c2a3445381b2114a24ec11b15b512161ca838d006911ee07684a111d627a2229c4f103aa15ec2ff40678046019a227cb3510d910f61198b1288371d14125440981020d6418d43ff955229ec37f885b0be50f565568441078a10b21c8caaf14a62bfa153ca7b054d0e1655387250de60e42188ce670cde06dc33d864104f2190c29e830f9e163be443388a3084239ea179c44508590b2622385dd0bae) (q (ReplayFast.packedGroup 6 0x1f341b4422184061f2c110492b9552169c3c9492988860a52491caad078a24323afc7eb0f79008e22180228ccf39643af4485961e210c333436b955600d4242836b06352176539885d1087210c70540478462011a173c09305ce2b8a48fc6151549245e15c845f086d24560c784de921b2ab4322879491fb2aa41138a470449139e273891f19b6128a47cc2330d6d1cae56b896d0e5622d623988b480970e5c02548f798a21fdc29d48eb956e1d9a3d9c39712ce1eca2cfc96b129e25321fac29107ea167a471c4a111f11f6655582e10fb1232e5538b45144d1c362a9870c918325cc465890e916b34b454848ab8a32255c435487d955216fc25f4877954e34bc2398d370b59195654e847c8c232a6430845c58caa1712330c5450aa6195c244866090eb15142a986570e1a1982438c8e9155d0a2e075828a90bb389c4ac484d9c4e265a333ce270ccd20c671289968c0722d43014813916a38423fec8130c051fb64098e108fcf353c495472b9a9e29fa135c26b1a491c261358d26801709ac005422d845a34922a9c22d1a4d1516116800a805b00b42a24541805a154a29fc02d1a45139e3f3854082e71f9c29f40f182e6139a030c0f100c11ab63408aac8d2f0f2c41844fb89f62aba287c50f155116f63958aac898b0ae42de426184c22ab2259cb07155905de4948aac81f705dc07d43cf85ca23aa0cac3cf032911f64c88aae88371a5c55643bf8152131217ec3bf0835064e55784b303260bf423e41b993de06e22fdc531040617ea1f7c8c307dd193e2bf87090c9d11d61e584748d47003c43842cf93de0b3a2d8c83b0fd9143e2d8884c87b3336c135823707b235644a28abd10ee143a2e2c6570b89198655e89448b8b19844a240eb81d614fa287cd271a46056a263caa71a5e11cc2ae4489954e34b42b6855c84af1bcc06386770c7a095a0b2c74d02c90f660058d270cad0e8e1bb87fc81c31294247824c811f2ab417d88bb144a288450a84c707b217144018aa5106e023c1e2843308aa10b42448aad057e090c35d899501da280407084a90d96069a047caad0d5a21742d3899f078a1fd4576816912c2143c1d189110d462a9c25a808e90bb2ab415c8aa508be110c21745c5943a289450a83d910ba2a9c3e58653021e2ab405485a7154a110c35684650d122ab44cf80ed078a2bb44b082d70d46171232dc4bf12e2196a42ec91115590f661ec8aac86db2aa4118836c87b3131c41b83d908662832263c4c712222ab2263ca1d1186230455384c7082a25ec42e8aa8898f2a9c50e88c31182200c2638875155a075c15f8197078a10541258aa510fa1caa43ac8c3118221d435a8aad08860f6421648759006230443a487d8276167243ac52b09fe185a263c8c1144a28744618aa90d6a131a42ec1db11422ab42bd84429097380c705882c867b27bc22c833c90630ef419a882982720a8240cc3611576279444647f593de1caa006c015001a2a741a647e985ee1e2a2a5c5170c260752037c54b00dd0d561aa8aaa822b042c08a862286ab0d5442e47e1903619ba147c45d051d1f4e350806681c303842ba47a38a72073a350c08907f907965568aa7078a028421981cd0d4207923c4c0ab0fa51d6e55788b714aa09323aac5bf14f606f23a1c3af04f5170601085c107590b4e17b82d28e57110c2ba471f891e0a54076827f153a00c40334711955e1b9e55485a70f251b5655386f30f96155a308c76715490ad655782f70901098622c88748027004c00682b504c109f613e83fc87df1c441f7455b94ba263225ac961004d05b60b6845a80f72aac03d84b48a6b156c41f82b91541139e18d831912ce0a14437449f893e09141ca861087b715941a0430d87b628fa00ecaaf061a2ddc00e41f98eb607e455344799cda24bc7374303860622dc23c40e78886039a199c9eb0fa229e429a40d590ce035215bc48f066501660c0817f09ce073415b803d00b11aae3f48aa88d331d1403742dd94aa0b72331c44309a1178625285e08cc3050c55e4097922e025a168c9670dcd06e629882d10685039e1e286a280c7039c03181b88cb71e8c3d88aba8c630e5c53346038cc2198c4218e0e8a6f260c4bc82f70bf9128e3f38536838b16144be860282cf225444981c50946059a317c2bf05822a7210bc4bb042d187626e887c86a3157c1a845fd8c8a149a2f3cce3156d17260558aeb039d0f861f08f008b472aac3aa804a828301e42e441318262050422b43f989e20fe22d0c83b15e516561bb890d1032193c0e742c5955e1a84162455d9a763542267ce030a9e2b0223bc815047d105635a88da88070b84201440d8ad6177a154c2a915590f8e2108aaa879b13c410c43bb857220a21bcc70b0b3d0aa622f82a90b290c4e1e589ef081a2702161c0950122238c553428d8de210920f1c4bb01fe078c102424f897612cc2cf421f87560eea032c5250e85018e0318065024908663d388f6842f03fc0f18854826b2a9c3e58585026906d604289e682cb159c2d041618c1625bc2fe41458a6227bc0a2408b87962492030c62f08e618c2028c5310bf5011e0768022807f03b4023402180422ab41e383c9114100863ca821f00421e243c787830cba018455687e501ca172c07f81db155a110c4798575082a2a9434c803f042e014455340618f2a0de410f861c80a3) (ReplayFast.packedGroup 6 0xa14141844e835b2ac4426419792ba224c43540fd8b6a03f20c8c3eb0fd505ae55588b702d503f653d863680c337dc03040f59532102a048c1fd0ff10186409885c80af314407587cb19b6338c475870d1a5e2a9c2fa85e90fee2d3c3e087d11e2a2ab40488e8304061e9c29880570efa1e0c6ac8875157a1d9c07e86151dda380c292852b0a9e199407a87a70ad6258403085ff0a3600640f28aae81eb2aac72282e1123603dc2088a711e82064455582e1155a246c30a80fd0f4e065c55680f50529065e2c589e7032e08644b3895d0f860b6434d814d060a03fc1918499039e1fac0ea881b103227344de4191998a064461e821901a614b414387231bf2212c5398ed902a906465568aab05c20284221839702720b040524139955a299c1e4842c80c3258409c405799b6002c62880eb19c623ac38486570f961c346978aa70bd21fdc5a787c10fa23c5455680911d06080c3d3853101fa3bb41228aab1c8a1d9c02b8cc515862a6469b80f7035a30f410c835d00c21f9c14e860308220a1c0c881ad0bd21e9c5a789e7010a091455582e1072613820c8cdef1bee204c42e86151c06153c7058ab103210a1e7808f030e9e10744e7828c835b1f2c5538091169e17a41228aad01420a1c16080a483233d047228aab1c9a3b6418840f7955a0f140d6810080af080c3e58aa7155a14c407a8091169e17a41228aab05c2246c2fa87c10fa21e9c0c88057169e17a43e58aa7155a080c298824501ea0a5202bc58b13ce065c4b380850f86200434d8057029a0a3c07b802111621e1214acaab072e020c07c8800851f150c34582bd0a1e0b6439c87eb052a206c44a8893051e21c214ac2bd0a1e146416c87390fd6206c1478a230bbe118434d87c2851f25944ae881903920fd2143caab05c22ab41cb8713015e02cc2d1419195560b84556891b078a245424688e1035a185400081910e72157c0cb87b30c621c4c13f80bd0629091655687a70ad625842ff89e70272146c2218afa83cb2ab42218aa709ee040416081e50c5101d628c873700e9074e322844c83872a3452c41ad8d8a23820d2c8c313d9064e16c858e82ab2aac722830e82a30ea426940df955a0f442844091907602440a88a7b0f9617d45538aaf0b6a254c06f8aad078a0ada034c443155e0f1431280690529054604885b50f9617d4553879b00be2abc080caad078a1e3206fc2fb129a29ec17b8aae8127040c080813881232aac170883b0f4e16d40d6896715560e5c1ca8375071a0dcc1b781a502a2055410185310122024c2da8a7b119217d44a64093955e12a42f487cb0bae2a9c28d803303262ab2048caab035a0e5c3d385b512ce0e541ba838d06e60dbc0d2869b02a2055429881d314f61a6c0a781530b6a1e9c29885e90f9617d44a081970bae2a9c46880df0a36100c25581cf00660d2c0ed80910126070c34a41d3955e12a41a5834f0bd21f2c2fa85d7154e0b0c28d80930d2a00cc14384f70399064e557828f090e064c15a41c3850e07320d2caad035a2aac0d28a7b12361f2c55341a5848a0c5c22183730cc60e5c298820307ba20ec0a389ef029a03fc23189670b6a1e9c07a81a501ee16d431b837506e60dbc410863308060c2c01b857b039a0d140e9862a834b0fb44db81a503861f042f485f51282288c2eb8a0906c2218440643178f962a9a122c91b0f962a9a0c9c19309c906b612281ad14f61afc55542458f962a9a0d6c1ad09422aaa0d6caab0b6a1e9c0d6869b063602142f4808313cd06b655681ad0a32146c2218628835b2ab43d38655155606b434d83e4835b1e9c0d686550b2e080c29881471076255c555844307ca0d5c1a984a101da0c5c14288690d16049450082450eb119564ab85b5010a17a42ef41ad955a112c5558283063a1a6c32a80ed09c201ec0d68577008204a232ac2351555165e2cb85b500421bbc35245a192ae0ce42d042b7856e2aba31bc8c9125d18b63f181cc8c4b1954557461f85ea023c5194523987a1fdc1454483954e34bc23988a4881b240420e861f0145102e69b837188e625b206ace650cd639ec0db88a301a90c7e68c872a85970a0c165431987962492106c31f10ae0c6404289670f4e17520b5c16b1555082e221862c832f1e9c31b4195891234640a141398f4e103207cc24301da110c43f40cb9556110c3168898809729ec43e402580962aaa000c0250a722aac24682ed078a262440d800108861fd449c8a9d0906032c29c8aab05da0f1424680011072206c3fa8a23112e22445528939153a120c25d844301f2244455386f90a462b4c4658625044203fc38f40cb852a25dc065840b143a1f7c07f88e10bf22a9c493892a81f312ec29c8aab1312206c5548b150fc2270409c82d711c21b52012c539155620e41e28aa51312206c000844312721f340128939078a1fd42218539103610b4555848d05da00041b886c101f216ac50e8443078a008410684bf12222a9a07ccaa90fca02dc0cb819501f2082a3e6c959153a289450a83c50fea288c44b848d079e23843ef89c1154e03fc09c82210bf20b5c40289270f9a2aa24acc08705291c7e0ca88a0841b091c38f40259272110c29c8aab091a0bb41e28001010e08340e68025062e0dc42164939878a110c160842c8e3f1e9c38f492f92ae16c23e6c57901b2035c2d389fa86d3))))) (q (q (q (ReplayFast.packedGroup 6 0x28e20cbce030e46065a0fbc2f705f627b20f7c6050aca279a0f5c8c30ac506fe6fc8e0b105906966a281f91a85065e2a78a7283232ab422c83bd0b7905ee3cc8aa082ab00e45818666829304d438a4139856e10b2097c3330b7e2a9c30e87cb0b0a29742d887ff12aa253c4f2838482371e843df87490c3503a616086a6817b021c55684690d7612bc4ca40878b4e021a049caaf14a224b2043c0e9154e021c3d38093155e14e429583ef017a00640c94111834a064a049c08712c22cec07486d5051a2a9c3798aad012618541e2810101421fd441f82c10d1e1e1c31240e9810e0a343d380e912222ab2074caaf0dfe14e429580bd0032183c010893a817b1bfc04389610ad60a342ff85e30a060b640e7825703d5021e2d38aab010e0e5c0bd8aaf0012149459d87a7051a2ab437f82e10a62185422180a1017a03a437f8aad08861e9c0508aab072e0b84097813905820292074caa70f0e1b5408d8a5303aa0b5c09c8005102a20fc16086a9100a0a5418287f5029207dc1e585770c4e26ec04a811102821d2416f821d0696125a05ecaab05c2030405e80bf0d961fe407480e310fe0c1a097c40500be02c40af4087810e33142928219187a1d9c66d87f7051a2ab40bd8f150a9e3d0477686151c06064408d812f004235646288ed9032d04be146817b15562ab430a819102363a0c722854f1c0605cc3b38cdb19c62adc2a98087198a128c54c815b0016195c6968d37051e0a743328411154e15b4292821905c23c547a08eed056637bc4cd8a7306ba23146fb8e0b15623b640aa411b8daa2abc37f878705ae14940ea8aa714a6002459d852b0f4e255c53d85a104be0264097811b08b6279429781ef0c4e05c451d85e30b99064614687a7155a05ec55786ff0c2a380c61e876719b6021c662852504321fdc78a854f1e823bb40c880211ab210146288ed9032d06465558aad02f618547018c3d02e61d9c66d8ce3156e154c0438cc509462a640ad800b0cae149410c87f705c23c542a78f411c8a3bb40c88e83056637bc32f86650822314454b828f133629cc49d8d5901a637dc7058ab11db205520cbcaab084239140b98ce3156e154c2518a9902b6002c32b8abd053a199420880d30e4629cc3358e8305c206dc0aa86ed1562219c70588a31bee39ec6f78e6505060e4c1578e5907120cac18e4191851a1e9c0bd8aaf0dfe24ec20240878ece336c61e817319c62adc29282190a561fdc3d3828d02f62abc37f8aab1e2a153c7a084211c8a3bb41a78e830c2a380c0438aa70f0e1b5412b81d5032239640cb80211ab2198433284110cd206fc0b98ce3156e154c2448abd0e46220452b8a98837f29cc7328e7b11460aac3768ed910cd065e555817b155e0b843d3828d155a1bfc2958087154e095c36a85250f0e07540c88e59187a05cc3b38cdb19c62adc2a984891a5a1854701834f1d06002c32b82190fee3c542a78f410842391477682b318a237bc29d82bd0cbe34dc332828f0822266c539866b1cca39ec45182ab0dda3b64433419187d606441bb82d90fad021e14687a702f62abc37f85250c2a380c295834f19b6002c61e81730ece338c55b85530cae2cec3fb854f1e8239140cb80210b823564628853b057a056c55e829d0cca10440b9855302b62af433b8e031d06146410c876715560b8478a854f084239147768ed9010e05cc2a9815b157a380c55684431d06146410c876705c23c542a784210f4e0a0c2b98393055e1a041c486c7037e3b642218eed0d2e396433481b70dda219c4518e7b1cca29cc39180f514a62a3425088d6837f03641a8868e810f37bc4cd8a730cd605540db8ab10dda382c4338df7114603d473d8a531cca3964250881f07d60ddc2c2890f0d6a021c1ad820c832f0a3455587a7155a05ec55786ff0a4a1854701852b069e336c0058c3d02e61d9c6718ab70aa6195c10c8b3b0fee0b8478a854f0842391477682b318a237bc29d82bd02b6197c33284111db21e9c55786ff069e2aac1598def1c063a0c28c87670012153c7a08e451276356430784d5157a29c433b868b133629cc3358155036e2ac43768e0b10ce37dc45180f51cf6399472c881f07d606441bb8a6105b2065c2ad83910c1206fc40c43518ebe21441a8436f8fd613040e7434f8b4219dc12f434b94e2183a18ac3af06290d165538a5310090c8e557860b0c120fd218ac2b9082501fe00586590cbe19942088669036e1094251841d153219ec69b80c50b5a01fa10ccf011e060c5420e41498a6203fc0a44045954e1bcc022417b82f62a9c3798aab05ca0a3459d85250daa2ab41e28219155a0f14146817b154e1bcc29286d5167612ec39786150fea1a3c41f8100843310c43c386150fea1a3c41f8100808b1d340228218862f2b5c1b8417b955a2aac0bd84de862b27444e983cc85a3255c16842719dda227c48c82708627338c4754311905219ba187caa714ba1cba185c17d0dfe061206cc0d907990b1e2de87f505b220a419e429593de117c446418f831e0a52161c6ff155d07ae5538a3d0dfe15ac3d381cf0d6a18f419183ad11f60b1c07f81ea81eb34bc07a8aa6857b1d9c54c42b7862610ba15acaa70002294c24e8626852b0954010822a851f0a3c2b685ac851f2a6443b421585720852146c0570dfe1bcc553817d1369091669b837083cb) (q (ReplayFast.packedGroup 6 0x3b641384105955a013455380cb0f4a1bfc3e580390b4e1e4c26a8a7b143a1fa400086b50afe2ba432740f784ae07ac02a87a2819703dc0268aad089600e42e98a7b133e032a07bc0f7155600e455682e1072e1da40128281023103de0268aad0eaa3a0c3b38eed0c2a03dc553804d0dfe1f2c556861514a6110c1e287f515da20145788285096903de07b87a7003103de7a080091c062a9c78a8a3d1bde15b46968cc5103a151432c86d50dfe1f2c3c3889f14a6356411b861f0222154c76c83cb0b7620f43fa84bf19b61ea425181f915320d9a07ac7750031032e553804d019600e206ac9ef08be1ffa065ca530dfe22bc1d240c592a205e205ecdf7099d01d655786c51369013e00d80ca809b2ab42218aaf078a028421682c10c4900e60c88c3d02e601d401c804d018a2aac62885230ea6154c3fb80bd01ea336c29d82bd02b6151432b8d59157a0a7417085a7054e10847228f1514e229dc7768e830f4e39642b9899f05063d040f78519009e01d45568039055e031455585a70f4e02f407a82e107260e244c180870f96095c1d68679089a172440d82ce809f2a9c697804f01ee3b6406a40f79e0210341ef82c881eb30f40b98075155a00e4157804d018a2aac62885230ea6154c3fb8cc50a7e056c2a286571ab22af414e82930ece021c17083930712260c38085a7017a0a9c2108e451e2a29dc7768e830f4e39644cf8f411db207bc07a8075155a00e4157804d018a2aac2d387a703de0b8405e8ed9133e3d0461e817318a2148c3a985530fee331429f815b0a8a195c6ac8abd053a1d9c1c9838913060a9c2108e451e2a29c453b80871dda3a0c72c8827081a03540698cda81eb03d414380d4818b013405e85a70295013603a80bd010e00e437f85a70d3e1e9c30784bf154e013455584211c8a356461e817319b6338c3a9870d157a21d43e88d2f01b21fdc7768e831cb20a1c4cf8f411e2a185476c80d518a2013e0b98ce30ea614ec15e8244809b1bfc55685a70f4e15ac51e8961080207dc403884f0b1a27fc280844110c6214c2f5862905b20b8c0a78153049e0ebc14489610ad61e9c42789ff020e21944d381df09f100e602788071556108472c8e451ab2013461e817319b6338c3a988751bde1c3455e87fd082219a478a87f71a5e2a9c03a8e83155a1854701854f133629cc7328e7b11460aac628853b057a34dc1b88df7099e1dbc01c851d12223d0202ec7eb0431013e02680751d062ab466287670c2a153c6ac817309ce21d46f7870d157a1ff4701899b161e3c546978aa71cb2336c25180f51bee0a3c7058ab10566228c1558cdb0fee30f46ac8c510a5a24445818f41020901360268f41018a02f403a87a71ab201742d384bf0f96336c0a883ad1556108472c8e450c2a153c7018def187a05cc2a28ce30ea6154c78a8a710fee15b47768e830ece1a1c0278c510a762a6476c822880bb01347a080c5155610847228def00ea3a0c61e81730a8a356472c8cc50ece139c2a9865707721fdc78a86151c06153c33284110cd2314429f815b157a266c5398e651cf6228c155851d00721dbc5588e0b1bee034c66d405b8c0e129a027c0d90b4e1e9c143840d0235013605e85a7155a1e9c02684bf0f9628741d6861504d2000435a404d818a2aac2468aad078a02f42d382e114a6021c37f87a7088608543fa8aed020216f407b82c108ba12fc06c87cb001229c43c3834508de2a8400185150f9e181c511897112ce279c2a382c90f86055c0f289a706b606740268505009e189c02e826701fe267402d84c9029a001c132415194ee0da20a5c7a70da60062062c5a70da602f43d380190ae102f65568aaf01420404160862480eb16d43d38075155e29ec37f8405003a02f41ff84e9094a28ec51b85b50682255c43d8519107602140a5880f02a102f603a8aaf0dfe00745558ed9041a0b8404280bd155e1bfc00e8aab0726138205ec075155e1bfc00e8aab0842396430a8e451ab205cc66d8ce30ea6154c3b38cc509462a640ad8abd017a03d40cb8e651cf6153c7018def1bee382c558876f054a219c1ec8603082219a414b820d0aca2ab42218f410b6a3c541308eed1df21a140628f0b05621072106c075155e1bfc30a87a7080a0a342da895714520cbc4f3814b1076255c55786ff14f61e9c4bc85a10012182c171898b112a218447440bd80ea2abc53d85b50f4e12fa03ac615041a01d41088a7b155a0b9421884bb078a1b3448d883b0b6a02f44a182e3112e22441ed887b03aa07fc2f2872e8423205c5554075841a01d440b8aaa80eb2ab430a820d078a16d43d3830b10b6255c03a800114c615c4553420d99b6083416f8aad14f60b9408086bb080d0836556820d01ce0842106c76702e6338c3a98cc509462a642a9899f1e862ab422186151c0635646f78f15162a04047768aad088616d455587a70ad627fc4ab81071c86153c0b98545056e3b64106876506c61a54314420d9cb2056c32b8abd053a1994208899b14e63994336820d1562382c02f8ae485bf15c407b8aa6856f14a420e81530226146c31440d98b4e035c06c42b39cb20bfc12f8e64851f396433686691cca1084721806084bf20c4421884c81ab180c0cb841101a9086616b89ab03a9083672c8e4d05fe28620fccaa71e061d3c20e88970bee288c4b88999133a) (ReplayFast.packedGroup 6 0x2aac170871285130aec394427192fa207c555839705c20a241bb855b06b609c2144caab155e18bc37e427181060f92133c71b047509960af827283cf079c34181ef07ae3bb212bc03b0a7a3b843bb424f9dc207aa122ce030a9e199202bcdef00ad08ee33d88a3032621e413c8f0b042108e638d8229836e228c10fc67b10f2064c785821584e6084629e815e841b23bc47a8730840f39dc14f41f9881e19f20fbc40f1df507be433867c83d7219c77d41df9cce39f20e2ce650cd9068e7328e7c833b151432c41978a8a195a005c00b0cad064e7a0864082f33d04324415f9e82190a0accf430c81054e7a1864282a302142c8414f94f62aba0a6c00f156903d635a80f48297064c557414987462aba0a3c8b9155505061e283188097012c55441278fe22ab2016c127005904de224849e8263061c18640fb878603ea093c4e70a7d00ce3e585a70065048622186450f7501ce4be8065154e1bcc52e807281ef17dc0a440e385162ada05ec451059501fe6f780bc80f325f41a1407192fa222a02dcaa714ba0c3c36e40579bee133c72640458b7e1f2c35e403992e620ec2f9403591e6220a019c5250c0e071200ec73d0c32103200dcaad006a0ef40a5801d00362aac01c803301ee038c553403380722ab400e8035078e2c9405a803302962ab401c803500362aac1e283cb0b1e1de400c4033954e057c01e82c10066048409b842e803b006c555880700362aac07685a7006a2ab4592856b0f4e00e44ff885e8037011400d8039004223e200dcaad0072011402b803507920f1c010801b02961bfc5538a53003a052c00d8aa704ae00d455683c50f4a0f2c53d882b11a6234441786b50fdd007600e838304f60b841cb883f085219144c183b100ca01e43e580f715a60f944488159065201c40a08531043a051a022caad006a0f241e38b250072008400d814b0dfe0f2c0438045123e016c170805500fe1ecc4b380850abe162c458864507021b1c4c18343102a206c27881cf0d6a191a03fc37d058219143a382e680b7006c0a58035155a0f14043891f12f216d441d83bf00b60b8a022c0870072008400d814b0dfe2ab45538a5304ae011400e889d05c2146436a85a70f9601543c3846f00e21ecc4b3855f0f9e0dba038c37d10e60532022c14b0036095c01a8aad078a0f2c53d8045105500760108314803700e400d80211275006e00d82e1155a00e40a586ff154e1b543e58787003a15a43ee878b130620fc16b808705c50076662881d09ce154c244808702961bfc55387cb0f0e1b542b68d2d00360b8455680391d06053c7a085a70ece108401a8e590042227418a8def00e23c5400e8035155a2c943d380390b4e03b42b589ff10bd0076722807f107e3b6400e40718ada3a0c7a083cb0b1e3b647228f15003a20fc038838080ff1624038c44d130611dc167401d85ae380c27387a7113e3bb4171852100fe336a00dc0390262006c05a893a803700e4098823902961bfc0a7801d14f62ab401a83cb154e098c52984a50a3e0f1c1aa8021164a082c00d8127060e215c1f389330aee1d14038413182622a9c01c8021127504c60a58a7b0dfe00d41e5814f0f4e1f2c52982631476021c17886b1123e081c4bc883b05c622541b082d7064604c4175414f955a0f1401a414d907e0b8a0a5c035155a0f1455740e3846602d435b40c38872115421940738f96201202dc00914f61bfc0fd887b112622542d0860913160fd201ac039006a008449d4057887e126c1d3823a808b234c53d884500ad00d60a68aab154e052c37f803900422ab4022805b0b4e00d202dc74304f60b844c187dd0f961b5441f878705ae14d404382e2806b2a9c0a58039155a01140a68aab098a081c41d8a7b006a095c52987a50dfe07ec3e580550daa1e7c4bc87ff0f0e0ce416b89e50b3e0b8c39283850afe0ad41d940578b6a1bfc46988d106721b2402b86790a19011601a814b154e095c3d2814d15561bfc01c8021155a110c2d38045006a052c5538257155a110c41d84d714f6169c37f83410abe1d7404385110672073c00083b2808b0c5417088f315da14643ae80870a22016c3c180450f0e1ef416b83871112259c40d86350ba9016e28c8aa714a61bfc3e588db100a1a1c02d4035955a053401c814f1556082c11c801b0f7201e41cb87d9092a0c1c1708769024e06a422185bd08ba24340d180e301860494039821f0069053e55684430072245c3fa814b154e294c3d3814d15560b842d386ff00422bb43e580d9100a1e1c5508521084905360a5814d01ee2a9a0a6caad0072110c01085bd0f2a02841608b110ee1031622084450189052e01c816f1559046e40a834281d3183446c404d95560e5c170868d01ba1dec322827f0c6100e65568039009a0284221868d01ba090c07680a50c8a00f4074844d023304dc094411181961c62027caab08860b942468355072e013c3548acd0c5104162798479151e145c44b84ca819737bc701854f098501360c88aa7009a00e455680cb0f4a012c0828651016602bc412410580722ab40268aa7019603dc55587a500960b841cb876908423964722878b1c061b5437f87cb0f0e227c6ac8def0ada34b462880eb0a8a19641dc8665082219a40828f411d063c5408880eb0aa623ac6718cda8223122455e899b14e6399473d88a30556))) (q (ReplayFast.packedGroup 6 0x34b423282ed0a8208a43f38216813b169c53086090b0a0584528897d0012119426e809d06ee125c393892104a60a820cdcaab15520adc555842105c2092c7228def187a05cc68c82c9045a2a943fb8c5100b6050c32f8d5b157a1ff42088aa9094234847768ed91e2a185470180cb133619ac17f87670e5a136c09b8231124e2a9c47e82ef14a6096c128817f043609d4322819b08ea336c14f872b1bee01fc72681a911922aac7418413009e01d41958e6c85ff39146f78c3d02e63464164822d154a1fdc628805b0286197c6ad8abd0ffa1044555842115521854065866b1c06266c78a82e1049612846908eed1db21d9c221872d09b604dc1188927154e23f4529820304b60944177817d02fe1d1413a864503ae066c363846519b60a7c3958df700fe39340d4807512fa16143d78e8307ee237441d8a6f12961abc0b389fc85df2aa411888fd0886088c05c85770bf204ec2ba424b9552060c55583c5154a092c26d859d027616f212cc8d30f91083e29284a68383169c3d58055126a0ed425e413d810a091c23d40ef955e079452983ef01da14e44b0870b0f96169c12684eb038203d432e8a49039e047c22d86530b8e146c09e80ef07a60fcc478820e83cb0fbc29c89610e16002428c80550d6a0fc42a882d9039e182c304845b0c8e23fa04cce451c9a2abc04c807514f63a0a08ac83f10760e02074c0ed0b4e1eac02a859908ca1a2c07481151556079412c411591220b5c278811513cd0bb67808f030102274400181d509e204542ee4239859a156a0e1c3b5137d066e555841f08460f840fe838d063903f648c823881333914726866b155602640d440e79bee01fc0d4409981fa3a0c04c402792c20f1450d80e712ee1fd401381c281df04f40cd869d01de12442ec41238a36146428a8ae102450bae0b9807119b508d60f0896c841f1b6c0ea40818a522a6c11a842480cf2aac07684a107fa0a042d38689097e0494033808106d6083c45441d195560b842508409115a0742078c08106b203c2173c4a11c850b7e010893a8427084c37442cb9cc2153c544423592c2259c2dc40239a322b5c011417782ee0ae4556407b95560a0c1c9823500f615da164c22d032d0b164b085670c0a12da161c2470f56049204bced9140618fc451803b10f23b843418777012d031e063870f07650af61c9807a854f16cc15342b7955e060c37e42b581da229a156c3c5125225dc044844301da123c0c18231114d0a9e2d782d88353396472682b303510a96118880a84db30f4628826c853f30f447b41e18842078455542959db23bb4451887905561a0c0c9827302be14f43bb8ee104ae0f8c01d41e1834a204442441b3809a0a52031ceed1cb23b6414f4031955a2abc23e86bb0201008e2d688b50fcd0016220811f0082008c0f084ef00c600c40d981d1010a00142788961096d0a7e1598e4d1cc2095a14ace590566071411441a99cc206a2145caa90172089212bc1b7114621e4341822903263c047818273084e274c0af884904ad077e0e28ed91cc2077c14582291cda39bc3b28904851b16a427987b50a990a2e4518ed90cd600ec14b81e684db1fdc13642798c0a279a13ac4a1124e2432111caa90462088a0fbc0a3003a25742eb41e79db23b840fb87770a7a057c0f3827280f72aac177807a83d719ac01d81b703d509be210807484cf2abc52a892c8477390c065404f9cb21084027422f85021dea0fdce031bde266c03f81fa843f057c139421d84222aa210bc0cb0e35084611789c283f737dc14782b30451013e334804e8393398450181a992c60a5c10f40978326025a0a2c52100c9050601c8aa9016a00e41b6412f930625e413d40e392f216a402940d580ca1cca048c9ef089901b6556843b00d901ce43c8f0b0a7a19ac01d81b71dc207e477a82ac809b153c41840398072006c02688b301222ab422183c5009a006c01c883b0eaa18542de80a1085a27bc16082c500e502465578a7b13d9013e0db82668073013400d8039155a05041e282c2807300e4555804d003625cc40f8aad088620ec19980d514f6232437f84710aea06a422a845d052a253c44a8091009e2ab2048c4e90522020c00382e1012103565558aad14c6006c5538a5d0de62ab402680d50b7900e65568615003600e4528804d0b7e1bfc4648a7b15560e5c40f80f3025e038c34f891509f6160446082e10515038e00d804d007216fc4648a7b0b62253c0fd883b01e6207c4ba8aab072e002452886ff1032072451b80e310660bb42c0828b1181038e46481fb0b3e0d241374099884219ac50182970475025e108827880eb19ac501822880e31d9c2f3405b8ece038a01ccaab155e12343d2804d00360bb42df8aad14c60f1437e8aa70daa0c2c2408a5d0f96085c09a80d504ea185404c8039028a14ac10e812f09aa20ec49e877d00b61cc4142833110ad013600d8aad009a14cc0c8844300e21bfc52888b7147a010c30a842d0b7a20fc4f7881f13ea01e404b82c713ed01c65568071155e01d4080404d955a0134038428b810609c61ad83e4842b15dc2b941eb9dc207e40f587770326085207bc52500f101c630a801b154e1bcc556844301420a2c00d8aa714ba1bcc556897d103e215426e87cb107e016c07b807113421fd429583c5012609c2145c101085a0f2c1e480930d96) (q (ReplayFast.packedGroup 6 0x34840148767198a0a4c01187fd0e5637dc40984851e2a1d547418eed0a9e3b6430a8e0300fe0134031855901120fbc2d388b710da03bc29582d8811319ac66d8d2f04da393c50182a304ad018e03f8def1bee204c2d389611dda3b6414781fb00c6107448c8e43084a07d445440279a322a9461e87f718a2016c690801d010200a43b38cc5052600b46ac872b1bde05cc164822d0286197c01187fd1bee204c2428047051e2a9c78a80ed0b4e110c16287551d0600247768ed90c2a01fc04c8a530886123c1e28929020225dc57680890d76009c34482b4813307ec03182e7009d011e553870b14a604d4023404f81da048c027841d0586055c074404792fa207c45b8033047100b678a8def187a05cc68c82c9045a2a943fb8c5100b6050c32f8d21003a02040148767198a0a4c01187fd005a110c07687551d063bb42a78ed905be0ab4584804710be18545538d2d02ae146c7018a530e161504074899b0a521dcc58788c503f625f440f88b7026a08e2014c0090a72258428c87ab00aa18342a8858b099a0ed416c81cf0c16182435a864705ae13c440a8809092e257c30989d9005102065528aa901c62a9439680990a9e37bc61e81731a320b241168aa50fee314402d81430cbe356c55e87fd0c2a380c4cd8b0f1e2a007429c8d21154e34b45298d37013a390c06580810b4a16ac2d484ff0742089474186530406043c1208e5901a9020661e81731a3208b455287f718a2016c0a18d5b157a185404e8e43019634846968d370a3202642a78def0592197c3fe8e0313362c3c78a801d12c23bb476c8903010200744b08903154e2a94554853912fa207c45b85850ab6244c050823111fa080c2e184e30a560e8419d40819cb2071406a8e83107606f44bc8a6f14ea02041d48065051a069420e896d01cd038e5848443014208c447e81330b7a10bc1e480e281d3181c10740e385821f9447240d5838a3bb476c81df1c9a01fc4b681e106ca03f204ecd19154a30f43fb8c5100b634846968d37003a2a9c1f78a530132153c6f78173059208b40a1865f1ab62af43fe8aa90c2a380c4cd8b0f1e2a14e47768ed905c203542d285ab0b5213fc1d082d9044a3a0c0ed845b0ca62a8c101825b04a21064087854904820b5c04a85ef0bda15bc1718645022a00bc22683ab072a1154211820901390356250801d154e0fbc5528aa90c2a14e44b0890308860284118892711fa0bbc101821b02fa05fc3a282750c8a075c1e586c7039e119449b80811496104a04ec96d03f502665548aa5030602844bd80b705dd025e3038ac4810320ec4bc80d4803b2aac00e8aaf0dfa0f1435d842d0885019e04e8aa6809f3c0478189d313a213c44e7874f0b4e02042eb89e70006038c378401d88862a943b380ed1c8a37bc61e81731a320b2411687f718a2016c0a1865f009e356455e87fd08223c545558421033600242d38d211dda3b6430a8e030196266c335801d155604dc2218aa501da013c170819b0b4e12841e2891112ee24a408087f50b7a030c5768aa705021aec22e8a530f961c2c34880e91402019c15a81fd0952286c123838d0a0e2a3418d84f1036900760858097021630f40b98d19045a2a943fb8c5100b6050c6ac8abd1bde380c4cd8e4501960b2432f87fd08222aac21080090b4e34847768ed90a321eac373801d19b62a9c0e38965053e0c5c0898df700fe0a1c04c4097998a0a4c3958df700fe393404c8a031e023c0c3a78123052e274c4e889cf09e204c455384831606025c741895707f204f425b41318b4e196c11f410b9c8a37bc61e81731a320b241168aa50fee314402d81430cbe356455e87fd08222aac21080cb0cd6380c4cd85a71a423bb476c8a7b14e23a0c00e8cc505261cac6fb807f1c9a02645018f011e060a544e989d11cc218fc72c8b0312fa08fc241401d987a05cc68c822d154a1fdc628805b0286356455e8def1c06266c72280cb0592197c3fe84111556108400485a7094234847768ed90a321eac66d829f0e5637dc03f80991e023c0c3a7808103ee00744e78acf0006038e3e089f902161072027cf150336169c55584a11c8a2a9401086150886136c16f8927154e294c385804f078a1ae449185bd027604c2027c04f154a0b7c553870b14a6008411886a50ece03b430a8f150842169c2508a7b14e21de43c78e830cba038c553870b14a6008411886a510aa027407f814c81c739640d48cc510be146c0b0404f809e2a9c436885509ba14ac07f814d0291013e02781d700aa15dc3b88b09026616f2027ce590336169c0108aa504621a9416f8aa70c021c2c221876701da2aac21084a11c8a30f40b98d19045a1fdc628805b0286348423282d7009e2a9c3d581a911b63a0c33b85a0809f331445e8b09008e217c149815703a2146c01189670196013c741883b0b42038c0b6886e809f39642d38aa70c021c2c529854f1bde30f40b98d19059208b455287f718a2016c0a1865f1c0619942088421001212847768ed902c2013c3d8841d003a083a0d4c54f1bde30f40b98d19059208b455287f718a2016c0a1865f1c0619942088669154e1c2c2328a530b4e34847768ed90a320bb4114871b0196008c14f8cda829b0f2c0a6827482c3153c6f78c3d02e63464164822d154a1fdc628805b0286197c7018665082219a40168eed1db2) (ReplayFast.packedGroup 6 0x1ee30a8aa480e72aa455286150a9e356c6f7817319b601c42a981970772380c3328aad053e18440ad8abd13362c3c78a809d1db23a0c0c880730efe02e405b8577005901ce776897d1ab6008c5578def154e220437c82671bee01fc0718aab1c8a01ec726826f083a025c2928072810b3a0c55580e704de107400186070f9e279c4b38085100102765528e831552008c5568f150c2a018424580b9016e15dc01640618a9e356c6f78173154a336c0388553032e0ee47018665053e18440ad8abd13362c3c76c8aa71a5a01844408cc51bee01fc1478767056606dc58688a302aa079a030c54f1bde05cc2a981970772122455e87fd1c06266c5878e59100e18445558e4511021084030807f051e1c6c72688a31cc2009a016c9cb1219008e05e8005005a008c552801b01aa064404e8a1b1426207c55684430fea0c4204ec9b5000a2a9401680d50322021c01180bd155a006c55386f314ba07fc18785830efa1e0430b82c7154a035400280bd005a006c0c2809c81ab0f1455640bd954a03c4002802d155a03a41e287a701aa03ec05e884701fa12c404383c508861fd457689f081fb001401680e901f62a9c07e8005005a1e9c07480d501f60f3c05e40fd954a021c43640fb8b4e00b2078caad078a1b5a05ecaab017a15ac4b0810681ab26d4553802d000a2ab437e8aab080225842b580e9078a1e9c552829901aa169c01640d5909e041c4f380d50886045c0868aed01e21d7455640f1810e297440f87f50dea222415d88590b2503a600d8aa481ab2aac16689610ad61b640ea80d5060500b65568911000a03a4077802c81d303a441f810081d30014011802d15522ab450e8aa704d20bdc07e895712ca2cd41dd80f101d20404000810b00ca16ac3f2898103b629f40e78a810a16119c343867e81e30014011802d143e284c55680f1143603ec0ea40fd800a043c07e87ce821f0014011802d143e284c55680f11436075407dc3c5088603ec259857513de05a2085c2d1028903f62d5836c81f71cfc55440f18dbe080c56c40e78aca09e2016c47d1559008e0028023131e2a9400d8aad005a021c40f83c50fea01e2016c0e7154a00b455640e7800a008c552801b154e039c2d3808710d9039e0c88aa4817b2aac4b0816a80472aa405e8005154a008c556877f017202dc27289151556258404786711251039628a80e8804702f400280ef000a2a94556898f017a2a9c37c802307d625f400083c50322207c07180e5107e20f407387ea81df2a9c37c8a5315a21e1a073c44d0ca60cf2072c2d700ca222c51181d50a561e640e7816d089d01ce2d5857c8047008c41f81008047263c00280bd154e1be45528aad01ca038c16b854f1c06356c6f7817319b601c42a98197077219942448abd13362c3c14f8611110201fc6fb825f05660f1477682f71cb23c5424780e7100e2aac72284211c9a026c7308ed9004601cc741897902f622aa073caad078a2aa458485bd02662b62072caa50321038e3028aa70aca155c10182210d66089a06ac4a5138902760028aab12c215ac55386f314ba02740ff40bd88fa2ab204ec47f121624242f0409b9cb210843b640998842280a044c4210cd50206118818e800b0014557899f0039001e2118007014501ee3f6885c80cf0f1c44d406395520954145404f8ae60ef4556404d81ca05fc2e54005954a007404480630eaa3a0c07685a708a22ab416281910a72002477682af133e3c543b380050a9e3b6461e81731a3208b421684d105521b1c2c78e03154e34bc263847305be356417581c10b8a2af46908cc50cca34dc4b68723161e0134149804f09060272026c539103e294402680790a56070a031caa5003a2ab403d804101da2aac250845105060fec1578393017a026c20d845d0131011e55582830579001600e8451154a1d9c07687f70a9e3b6461e81731a3208b45568f150322267c2b082a908360abc3318eed1c0627bc22a845d01aa007455284ed155a15841e4841b12fa207c0dc806714f6169c4f7869714a20abc33180ed00c6020402388b700320384123800481ab02242d38a7b14ee3a0c628805b1a42050c04c82c501aa03b4010823105be0df455381e5150d03566ac85c5157a199406a853912c22d942d385190f5601542c58513162e03d40e784d50c8e17ac2f4811b03a903566628293063e1c8c587804f013a26c466d409d9bf206fc0d9404f9e020f7c027409988a203b4555807b094204dc02081470d3608f40fe40898ac22ab41e4841b09da2aa40338231114204fc19f4067955a0abc55482a511421e743a24027852a0f5c0134063955a294440f897d00aa1eac5b28a7b0b4e0abc28c808916ca29c453d8aad077a0abc22083cb00421e0c217837d00ce27bc22a845d071e0e6412a817503e20cd403189b28113020445b8539162e24d4223804301ea239c2cc85e5121d020655584a107260b840a3832b0711018e4be8697066a207c0b187af0ca614ac1bb855b09720b340a384a11555013638b88cf0b350076552801d032100b61de80fb05fa0c04090402985ba2a9a013ced903d5007600e8aac80472aac20e8919112e1454078401d8052007404080ed0b4e110c162802d1ab2009c48880228053110c55783c508fa1aec216402388e637bc61e81731a320b241168aa50fee314402d81430cbe)))) (q (q (ReplayFast.packedGroup 6 0x316088801a80cb01945524047808e2ab2046c1b70119030e2c28a550e5102e672c8e430596068a05bc44301da1f4c3a840939cb2108427a406580ca1a4c553407b955e22ec04980f300f5024638d88a3003706dc00d406582822abc0328aab147a2ab404882af0d5a098c45f4091955a1a4c01c8141155e019405a87fb118e05fc32286e101de089410186f90aae227c7768def1ab615b46968c5101d606741dc825b0422390c5558ed9049218542268e0313de115466d81330cca02441af80c3161239643d68489157a032c38d8297016e2abc51e8263018a134205bce83130a228c211801a8123207c07b8090811b3bb420e84d9011902460a08aaf0df20194555803914aa22dc4be85850e521d2c11980b680cb1a4c0328397016a1d0c1be827b107e1bac04840b791ba0cfa032c61512f220ec0328091816a05045578aa70df22ab401c88c704661a943fd817f068a19140484093955e22ec0f9408d8e36033a03dc70509f501b6009897d0b52025c40f88c90ab6161400e8aad0882294421681390d8e008c19a817108da194c0ea87c5108a0f040d0888c80cf0074556857309da0f24450889c80c7004c0438200808f0f1444d404380262aac55788b7147a2944556801d055e1a040498afd049a05f4553877f017202dc55682150039006e43c81ef00f5004e0098aa9154a006c0024013954a001400d80d5155e018c00980470df2294c556801d147a22ec15780428027004c5528aad003a0abc002801b1556019c40380dc808f2aac250801d05062ab41578573008e0234215806d0aee0d4c1ab86e905150376556801d055e110458488230536239409980b7127d00ee4518a890075018e5528aa704aa05d4556801d000a110406e801b00c6089c54581ab035e0f1c13e40cf8cf6033a033caad00ce0072021c043113501fe127807e819f01c445180cf04e501ee03c807b043d01fe03f80e307ae3bb201dce6100760aac03f40e383f2039a03fcac70d0601c4139815f00fe3b643b14013803a2ab41578013113a02e407140cf819e057a071caad01c60072073c07100f20992071c5771135035600e83d5155a0abc00e40d3955a007422586c681a3228c067c87900f1031e55680010e05002e135800a8187021438440998b4e08fa045c71b01321564045409d81a2114a04dcd2f154e11cc0ce408b9c8a2a22044caaf0152031a042caa501d60c4a03fcf0d0df501ee785817880f33c2c37d40759e2a0562038cf150325018658781c480b710440e24057961e19a2022c0c3155900b60228aa8804f022c157889a802702dc00940238d8e1a5c216401d955a008c00e802705820afc2774027954a035401380790009008e0028aa7154a008c013c01d1552060c013802d1552001400e817d00ae009c0168005003a05f41338aad0cc62aa400e82bf05821d1202bcaa70316063455686450cc6024a016caa9003a05d455680d5000a00b42218aa7155e2aa40028027147a258400e88bb01c6098c3698663019e161c338827f05821d12016ce831e2a0182013caa9003a05d455584211e2a03547228d5b187a05cc62887f7005a2a9c552805b0aa6065455e80cb000a336c14f8611110201fc72680990a9e380c6f78d2d0ada06741dc8665082202245548585155e29541f5897d003a05f476c809d032202847768027000a00740be82db155205f40cf88fd0e422372013ce83004e01d431f8f011e062c0c21389d100ae1edc04285ab033e1a943d78ad2804f228c0134057954a1d9c66d8cc51ab61cb4542402d955200740ba8aab0842396406a8e451ab630f40b9802d198a139c2a987f718a20a4c308815b157a032c38d854f1c0637bc0cb83b90cca10443348aa50ece336c069807f1c9a026c1558e61154e34b45868b030c76081c78a81e6805b2aa400e81751556108472c80d51c8a356c0b98aa519b601c42a98195157a032c38d87670a9e380c6f78d2d000a2a9c2b6819d0772199420886691e2a01ec55281911dda3c5455584211cb239146ad817319b601c43b380050f6e3b644ab80d502e6154c0ca8abd0196153c7018def1a5a0014553856d033a0ee43328411053e16a43678a990f9e10744408057005901ee741807b12d201fc440829f1531038e55782a704c5036672c84210e35035630a8aa4803b2ab400e40bd8ade1912016c6690391008e2d3801b10da021c0c8401d803a00b406c80bd00462abc552801b12fa035453b8a7100f2064441f808714a2207c03289f105c61c040cc832d0fea224c1b082e907960a444e681e9120e093206ac0bd154a0074016801b12fa008c55786ff01aa20fc071875d1549038e0438009103e27c4171870103321fd444983cb082d0356552801d005a02f403cc44300361bdc043881f0d8e01e205ec615154900663bc801880e703740e9402d805a001202fcaa7119a28441bb402d805a01cc02f8aa9106e2ab42bd842d07922284111407b91460aac0f3407380e600b40118aad155e2a9c529844310761be42d482b101de25e4071868f05ae07543fa89eb16d61b1c4f282e307960f241db837f0c8a14ac13182f10442176c0ec81cf14762b3c329871d0c4d01ce30a8aa4805b01cc0118aaf00f600b41f5809d955a0f2c2de866305b227bc41f8ad4805b01ec5528aa91e2a01cc1e58e83004601843bf80b70059) (q (ReplayFast.packedGroup 6 0x3a0c26c8aa1107e033c2268985072e116422a845d0412390c776806c808b07642bf8151010d00de3498aa714a61e0c3c88b65116e2984006886d0e7625f408180c2805b2ab414c8aa4804f00140328181069900365538579006e188a000c0011559002655387cb0afe188a000c025004e244455380510f961c2c552803514a60f1424782f7001a24445538aa500a2009c02285a7078a00b4555829905ee000404787cb0e16294c35e8055141e018400489830a4e0afc35d8757008e0f140ec81e314b614da023c1cf03b6191436580d2801301545558551154e1c2c3e586bd0012294c01c804701ea19dc2bf80590c4627e40ae809e808f2a9c3e58598801b090c22180b7001a03b43fa804715da077403e81b10bfa1b0c3de409f9556202424b817112b611aa030c911154e014438585a7008a1f2c35e8a1b078a15cc0168aab00aa018455282990002123c1e28911154e294c35d82d308b6115c0e780ff03b2296c3224061885a01840168aab12222a9c5528051004e169c404829900aa0bdc00087cb0e16294c293898300720164234845a80c311144af4059954e1f2c0e785c9040a14945204039954e15e43578622805b01840028911154e01443858189030e060c02c802d007101865528035000a12b202cc2e50096020c1cb83c5092606240c386bb153a17f413b827f064a0c82028c0451551011e24783c50d46011a025c00f00220b043184047800a090c05b4037822e27e2015c047088213442cd4025800a00945548347008a2a9c4638aaf14a605fc0c086450056252c4a384750f2900ae552804b006e00945548005118e05fc0c08645008a2abc1a38aa714a602d452787970406198c05e893d12862524062808100b2075c3ea802b08ca14c42fd813f155613f4171841b13460424193404b804a2aa400288c702fe06043228045155e02d43cb82fb11762aac1cb8137010612841c5831b06ae2a9404f86e8806f00945548005118e05fc0c086450886049a018c0b30fa900960128aa480570e5c35380cd00a1009601880250eaa2aaa012c025154e00d40028243010611ea012c005006e2aac1cb80b9004a090c0768443018e1aa40924025800a00dc385802b01720094016403794f616fc0de402b94f602e400282c1016600dc353853112f216fc06a80450056209c2e8804a8057001401a8243154e018401540d5800a0b0401a80ed01ae16fc35389790a62075c53d8a530e161f2c413888f0afe035416c82f481ab035455540d7954e1d544718aaa80572aac1cb802a81ab0e5c066c0b3007a090c04180cc81730bdc55782e10eaa2aaa030c83b0f35016e22180ed0d421d42009c0131559015e2a78e031bde39644cd805700c2108411d4013916e004c0328d19117602d41198e831cb2023c17d80d507361e2c0d38def1c06153c05c871306fa149c721839d18a20ec4075822d032e02646ad83b9154a1adc10887fb1a5a1134370845519b63bb4104835f0bce15743728abd00b5026655282fb116e004c45d80b50a4e08cc35286b7089a27bc22c80d7154e260c461870b00aa0b644018465126e026206bcb090fc60314099877081730b0415f8745116e004c11980b5010208ac0378aa513160f2c40180551612110c099857480df0b0415f8745116e004c11980b50456080c04082fb011e2dc455286b7154e294c38580b90032015440181db0ca601bc32240d58ece2a92069c0770be1031e1178aaa817b2abc529859b017a2b22062c3c70f2901160228aac80cf2a9c52e83090e0d0116552800500ca09241e282ad030608cc05a86ab0d2608ac1288aa705ee03543ab86d1008a000425481a70cea019a05ecaaf14a613aa05ccaaf14a60de201ac03500450276170878a810f1d1442081cc810320d4554402580ca2aac01284ad04fe1d1203dc0b500ca08cc5558083072e0b8413d87f900f20df419480bc80f305fc48e406d8b5a1eb4062406784b2105201dce03007500de1608036805b2aa453d802c80c706740cb856d1a3208b202dc96d007737bc332803a809f37bc7018e591c86032c02d81b70cf601c4139815f00f221e4451871b046a02e2021c44315f500e626d862c801b123c00640058046001201ac06500722aa2013c0050047009c55580230b56004c2d385a512fa2aa45528043044a0dec1018aa70f5e29742c281650c42194c3268288804f008c2d58aad003a009c44e4023955a008c554801d055e00d4013802300ce2aa201acaa5008e010a011c023009e0072011caa5003a2ab4225801301c625f40318aaf055e207c04380d3006a008c16b888480c72ab400e82af07a900d6009897d0139009e0098027155600d4557807b14f62aa40218aa4806b2ab400e82af07a9009e2d48aa5004e2ab4552801d0896038c0098063000203cc0638035046202040c18ad90fe6080c553824107d60c2201ac0e301ae00d2031caad02de2aa41f48aa700c62a92013c027155208c4522806c810302040318aa681af035c5544035802625cc40f8aad078a20ec01a406d803a004c55680e3155e03cc4648aa70ec213ec53a8a6f055e01b2013c013155a007455786ff004d035e00e80df010d018e0098975003a037c031409d8026035c04e40e38c2a2a9206ec0d901731dac05c40d596022aba067c83f10760df201dc76b0a9e1eb4065871b0075) (ReplayFast.packedGroup 6 0x34641168cdb010a065432f86650ca619343728eed08aa03fc74189ef001602d411986a500262a9c036800715563b642a78e031a5a314407580491bde197c33286530c9a00042bc85850afe1cd416b805d00121fac6a28887144616b42f789a5133a142c01e8f030f1e356c02740138c4600542bb801f005226144c182cf0036207c0094015800a008c12480b5046600540c0807705f210f40dd81a7042500a60028577003e149c026825c801f0ae4007844c80230014553817d00ea231a007c45f1549002e0058aa5000a000414582c1089a04fc058400b800a0b04008800f01120e0c55580050002002c3f1401f809a1912009c005155a092405a8d5b0ff608741128abd0dc2096c7768423009d001e556800100260014012807b000300146968007198a20740248aa901123a0c6ac8aa71db22a940328237006a2ab40c881951a32110c776820b157a0a7412180ed007e010c03586e5159637bc06481570ffa007c701854f133603940e885290ee60084023896d0ed606b4000802d00cd007e0bb8aa4802f00140088017057e1f1a00dcaa700ea01b440d881500721e240ea40098ca600840e74007954e007c55280351a3235646288009157a001400d80c1017e2aa404480af154e1f2c2d38aad0116180403a82e100962a9401a8083072e10846968d1918a2336c04286e5005619e46ac80eb0092251403684a1104a15dc003896d06ca016c34a80ed088604a2003c00712fa04d42c2803300be01a402982710e4d001e2a782451552022455387cb155a00ac33b8aa5010e3a0c72c8007107e20e421a806f08b23914776803a803f2aac010806e803700145538aa90f96169c556808b1ab234b462880eb009225141228aa5006a020c04482e1072e346466d80850dca00ac33b808700e200bc1c38873012e1284014800712da01ac3b9400981d608b40a1808519b5001e7018def0ed6396476c854f00aa001c00d80891d062a9c03a806d1336015c02c81b7114601fc0498a891c8a007c01081cf0012193c0b3820c8053001402a800700360b841cb8aa700ea01b401b80290b0a0cac0b383e50642010410682850e62237c476890f00fa047402880448117001404e8089804a2ab2038c05100e101a6028806880530144014402d80a200b2001c051000500860288020801701440058aae80df0144037401380a2004a036c05100d900ee028803a809f0144027407f80a201fa02fc05100bd00660288018810f0144388407d80a21d6a023c051008d00de028803680570144015407980a20eca00fc051003d01d6028833680830144325403d80a2166a00dc0510035001e0288006803b00f4020801c80b3380c6f7854f0ed60162028caad02020b040284071829e1942034caa700da0cdc09a806880532a9c3e5802880d703e40024059835a0162000ce031bde015c06e81b7000100e655387cb007216dc3ed40018cf6034400040698c9625f40344061815a005434c4001800201840384031858200c2031c02300f1016604580d88093018c04d402d805a00d4552402d8152029c05d8aad0a56075c4be881f000a192c16a8055107a0d0c12180ed0fea110c08f83cb0aee0124070834d00d60164016406f95521f2c02386b500550006000827280cb336c55280351a3209aa011c065004500060af800102a5000e0018aae8027004c557406d94a62aba034c0c3155d0186000807480bf017c557401980322aba014c029155d016607a8aae80a30004034404787de2aba022c595155d00de46a8aae805b11d4557402b8b322aba010c539155d007e4018aae803729c4557400794ee2aba001caad0006001c2df81bc80170094003c007013200840018001000a002c2748aa50d262a9c529858f011200ac22683cb13121164179837d12ce1f2c02a80ab039e119410281ed0c9e0b5c4c989a511e2239c2a583d2801700143858aa70d262a92003c53900aa0ed40028007000600042c7898b131202ac002806504660afc16080550296200c4988044800f2a9c3498aa4800700141198b650f221de43c1878f155a2a9401a8ab30d26000c55389ef14a6113415f82c10e8a14e402a8007142e01ba003c0070582076c322825d01a5001e0e78205008a26840704003805a2ab453d87790f1e1e0c5598aa519b600dc328854f1c0637bc01a8d19001609ac62880850286197c33286931a5a1b9402a8aa714a61e445b2800d1cb23a0c5388a7700023b641248047167604bc7218051025e390c59d897113062ab4328854f1c0637bc01a8d19001609ac62880850286197c33286931a5a1b9472c8aa71d06225c28b8003107e1d04371826113b23bb42aa86730b5a072c27980cb00ae028c04840038006390c55682490ca2153c7018def006a3464005826b18a202140a1865f0cca1a4c69686e51cb23a0c2268985073e116422a845d0412001c77685ad0196015c00d88a30e3604142e7801e80a301445568693154e294c1198035107e0afc16082190e8a1b0c23281bb00ee1b82028c44d130a116422a845d041211942d680cb00ae0232023caad14f600b43bc878f0f062acc5528cdb006e19442a78e031bde00d468c800b04d6314404281430cbe19943498d2d0dca01545538a530f222d9400685391cb200040238aa714a6036c3268059131618e2023c097083a2ab41248ed90ca2))) (q (ReplayFast.packedGroup 3 0x4b411280031611003e0028011154e01b400080b504661a94004862713de003c005801308b22a92009c0130bee2c141e58aa508aa00543ca82bf003e04ec21e4013800a0044553806d000202d411986a5001215242bf809500161fac0ed825d00c215dc486400d800a2a9c0368011000202d411986a50012152404a800b0106005c2b78063039900260028001002227bc00580b5154e08cc352800700da19340048397002e0b840978569019e02043de84fd001a14ac3c885b700f10026553865315560084004852b008e073a004c00500222a9422c8aa700da3b640078001117e153c7018d2d18a203ac0248def0046) (q (ReplayFast.packedGroup 2 0x2c00080b500061dc457b87451612009403d8011000e04ac00c85f91262009a001c0050016000401280b5001a005c040800300f50036002800100162aac0068009057e1132006c003010100260128005001e260c0068011154e01b400080b504661a94004862700162a940028aab016a115400a80290276) (ReplayFast.packedGroup 1 0x5528001000a2ab422180ed04861a3400180a1014a00c400e8118800701cc000caad0012110c00082bf078e10da000caa5000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4900000a00000004000a000000004000020088000000020240040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4900000a00000004000a000000004000020088000000020240040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4900000a00000004000a000000004000020088000000020240040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 45, 53, 87, 91, 101, 122, 157, 159, 174, 205, 207, 228, 231, 234] 0x4900000a00000004000a000000004000020088000000020240040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
