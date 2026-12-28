import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ba1742d84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422644b889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x138840))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb2d5e2ba)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d61b435863) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd259d338)) (leaf 0x1ee2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1101c7)) (.fork (leaf 0xd619c31823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4b81f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c64869)) (.fork (leaf 0x106a0b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc357f2fc)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622a452889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdfdb824c)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19631c61883)) (.fork (leaf 0x1021842f851) (leaf 0x12c828))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17627c4d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21dc39837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c63857)) (.fork (leaf 0xe21b43284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd9dac248)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xde19c31847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f89d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1d439863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac578ab)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x128820)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x118a2f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6d66234)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15623c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd5da4346)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1d232462889)) (.fork (leaf 0x107163) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63b4758cb)) (.fork (leaf 0x102a03) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758723e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x14227c4e89b)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca35462845)) (.fork (leaf 0xce19431823) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xee1cc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbfd782ee)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21bc3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdcdb224a)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x12622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xced96242)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe7dc8250)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2d84f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1722644a889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xea1cc2a835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb4d62234)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x11e23445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd45a1246)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac31823) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x17e27c4b88f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43a839) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11f80e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c64859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16625449883) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe0dba24c)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5)) (.fork (leaf 0x17a2744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbdd742e6)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2444788b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdbdb024a)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x2022043f861) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x121892)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x116a2b)) (.fork (leaf 0x1e61d439853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1458da))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe65c5388)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xbe15c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17627c4e89b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c638a7)) (.fork (leaf 0x102175) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8d6a236)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba15426845)) (.fork (leaf 0x1131a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x114a27)) (.fork (leaf 0x13a2444688b) (leaf 0x141852))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xea19431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021f42e83d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x120810)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c43786d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2dc578a7)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x148689288))) (.fork (.fork (leaf 0x102159) (leaf 0xe3dc024e)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x79072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11e80c)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1ac3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239434865)) (.fork (leaf 0x15229c52889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63cc59873)) (.fork (leaf 0x14224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12681c)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x15a29416825)) (.fork (leaf 0x14e29451883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18624c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd0d9a244)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239452865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb0d5a2b2)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe95cb252)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b22644b889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11a804)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc3584b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10613f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123816)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0xe619c31823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021e43b839) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc4581300)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16228448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe05b924c)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17627c4d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee39c53867)) (.fork (leaf 0xf21dc2b837) (leaf 0x125643484))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x12589a)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1121d1)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f891) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x2022043f87d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xcbd9031e)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0xea1cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc5a8b3)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2744a815) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe5dc4250)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1be17c2d84f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xea1942a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb7d68236)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19626c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x124818)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d236464889)) (.fork (leaf 0xea1b432863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63b47586b)) (.fork (leaf 0x1021f43a85d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc7d8830e)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x10a16f) (leaf 0x114621440))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da394568a5)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2644a893) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe35bf24e)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1111c5)) (.fork (leaf 0xd619431843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x6704e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1dc33857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be35c63857)) (.fork (leaf 0xe21bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0x102145) (leaf 0x20238440861)) (.fork (leaf 0x10d1a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63cc698b3)) (.fork (leaf 0x11018f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdd5b324a)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844e821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x18622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x122814)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3a472865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x129822)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xfe17c2d857) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1722844c889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21d432835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b235462895)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15623445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd55a3246)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1a232462889)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1021e434839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be35c4f897)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a626c49883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12781e)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c32863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7)) (.fork (leaf 0x17a2844e895) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33857) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11d88a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae34c63897)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x20220438861) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcdd94242)) (leaf 0x1171b3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61cc31853) (leaf 0x118629450))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f63cc5d8b3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe75c7250)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762744d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de39c638a7)) (.fork (leaf 0xf21dc39867) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2744688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1121cb)) (.fork (leaf 0x1ca19431845) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc9d8c240)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c437831) (leaf 0x115623444))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c5b8a7)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe45c124e)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe61ac33863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4d897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x1722a453889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdf5b724c)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1141d3)) (.fork (leaf 0xde1b435863) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16629c51883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da394628a5)) (.fork (leaf 0xf21d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xb1d5c2b6)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x115197) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xea5cd252)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1742a84d) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x112a23)) (.fork (leaf 0x1722644b889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d439835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb355f2bc)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0x106605262))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd2d9e33a)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1111c7)) (.fork (leaf 0xe619c31843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2844f88f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e43b875) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc3d802fe)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722a452889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a224446889) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdfdb836e)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a631c61883)) (.fork (leaf 0x1021842e859) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17627c4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21dc33857) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbc5712e0)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21b42682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2744680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12581a)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xde19c31827) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xcb58f240)) (leaf 0x3643c85d0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63ac5d8ab)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 7 6 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045e8b9)) (.fork (leaf 0xbe16c2781f) (leaf 0x12b826))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11b806)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19623c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1a432863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1021f43a86d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc758730c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c23646a859)) (.fork (leaf 0x108a0f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2ec4f89b)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe2dbe37a)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe61ac32863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x5b036)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc05792f0)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1b235c2c857)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdcdb2362)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e635469853)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1422741081d)) (.fork (leaf 0x14227448821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14622c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcf597242)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc5789f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b22644a889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ea1d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb5563234)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc738af)) (.fork (leaf 0x13623445883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd4da2246)) (leaf 0x1ee2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d232463889)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4b88f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239454869)) (.fork (leaf 0x1021e434859) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11f88e)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16625c49883) (leaf 0x145683504))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe0dba372)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c32863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x85)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11d80a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be35c69857)) (.fork (leaf 0x1da1b42682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e27c4888f) (leaf 0x142854))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdbdb035e)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce19c31827) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d632c5586b)) (.fork (leaf 0x2022043e879) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcd593242)) (leaf 0x1161b3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61dc39863) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe6dc6250)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18e31461883)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023f47d8dd)) (.fork (leaf 0x13e2744d81b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x108175) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xda19426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2444688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd85a9248)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x10f1cb)) (.fork (leaf 0xca18c22825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x120890)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c437851) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de39c578a7)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xe3dc037e)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619431823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c72869)) (.fork (leaf 0xee19c2b837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11e88c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x1622a453889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e634c59873)) (.fork (leaf 0x16224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdedb624c)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x10f1d3)) (.fork (leaf 0xf21a432829) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1941a825)) (.fork (leaf 0x16629451883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd159b244)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xf21d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb155b2b4)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe9dcc252)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc217c2d857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422644a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xea1cc32835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb4561234)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x107607262))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1922a444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x123896)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021e43a859) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc4d82302)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23646b8c9)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722c454889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x340580a012223846010) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe05b9370)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c851) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c470881)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xbd5732e4)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c698c7)) (.fork (leaf 0xda1942682d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde1ac2784b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63d479873)) (.fork (leaf 0x10e18d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdb5af24a)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844f891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x2022043f879) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x121812)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61d439863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe65c5250)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x202304588a1)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d88b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3a473867)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8569236)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac3282d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x20230440841)) (.fork (leaf 0x10e1a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de39c5786f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x124898)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1b432863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xba1340e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021f43685d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc8589310)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235464859)) (.fork (leaf 0x10c16f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3945a8a5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe35bf37c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619431823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x6a054)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc157b2f4)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1bc35867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae12423843) (leaf 0xea1cc32863)) (.fork (leaf 0x1111a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63cc69873)) (.fork (leaf 0x12223c46889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdd5b3364)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1dc33827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844e821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14624c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x122894)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d239462865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1298a2)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b22844c889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21d42a835) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6565234)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21b435865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac738af)) (.fork (leaf 0x19623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b232462889)) (.fork (leaf 0x101163) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021e42c839) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc6d8623e)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee35c5b897)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe25bd24e)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354648c5)) (.fork (leaf 0xce19431843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x87)) (.fork (leaf 0x1ba2f45089d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbf57723a)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3582f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f63dc79873)) (.fork (leaf 0x13e23c4580f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdc5b1360)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844e891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x20220430841) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xce595242)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3946a8c5)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe75c738c)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a631461883)) (.fork (leaf 0x10aa13) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1762744d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de39c63867)) (.fork (leaf 0xf21dc39857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba56d236)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0x133836))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c4748b1)) (.fork (leaf 0x13a2344580d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd95ab248)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1131cb)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f89d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021fc3785f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13683c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622bc568ab)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe45c1380)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10d1c7)) (.fork (leaf 0xd619c31843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4b88f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc357f23c)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a453889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdf5b736c)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1181d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x1662ac51883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15224444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd1d9c336)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da39462865)) (.fork (leaf 0xf21d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb255d2b8)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13225c4a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xeadce252)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0223ac75113ae26fa238ca3301fe0832237c6a90e31094e0d88252877b0ef41dc828c88d31b3c22a4457917e115a231c37106e60a22230c243112e115e461828e88ab1aa434044538e462b6c38e442d95221df2213c82f06d724dc481435d86da0dac1444243946e224c121889686b30d741ac8288884b0cdc19e828c88473af4766431d863a346a210c31d1a31105618e8d1688070c7468a43e5863a344a168c2d118590f8e1688c2a87bb0b4461443db85a2309a1ecc2d118490b5616a8c1e87af0b5460e43d585aa306a1e9c2d518310f4616a8c1685b30b6460043c785b22ffa1e1c2d917f90f0616c8bfa87770b645fc43b780162fc21d3c34d173d0e961a68b9c87470d345cd4399869a2e621c7c2db16f90c061808b6c871b0c045b5431986322d7a1a8c31916b90b5e5a7835105ae2d021c5c35116790e2651785fa856728a4159407d945201f2027ca2d009d0e1e439840f07cd0e161fc83e887030d9c144437d89860dee351872086f328d425c837585920ca21b7cd2f1a620b2e1658a34863b343c0008d1085fb0c3c02a831685bb2dd45bb807b8bca01ec51b408d811a28ca16ccbf5052a2fda16acc13182a1aba169cc0314f2301209bcc2f026e30c2168cc210532308a0b5cbe317c229cc5dc40cd819a2f32005c00b17ba2f34167800b06460d345ee816b171e2e7c5d8800b069a0b6c5ee816b17be2f145e38bb9175a2e741b78b8c859f2e8c5388ba482d72f345c28a65170d002e1ba816b069a2e841918b93063a2e0c1808b7305a60b4416a82d905ba0b3c0058ecb1d922c0a005c00b16210b3e1678b1e85bb0b7459442d985b22cda16ac2d5168d0b461688b5685a70bf45b2416b869a0c8c16d830106322ed45db8ba5173e2e3c5c88b8716fe2db45af837905ae0b4c59f8b4116762cbc0b58b2c86f32d3c3238b4a86eb0d3419182db17922f2c5dc836117622e7c5c8836f96fa2dd452f8b7686c32ee45d18a6b17490d461a88b2b05222cb21a8c2d3165d0d365ca8297172d0c8e16d831d17010b6e191834d05b60b5c1698b5116a62d2c59f8b4116762cbc0b48b2c869b0c645b0432386022dba18ec31d06320bf45b1431d86022dc218ccb5900062d6a180cb6705262da217ec2d105b62d52168c2d505a22d1216ac2d905aa2cd216cc2dd05b22c9a16ec2dd05fa3b247638b0085fb002c58742dd859e2c7216dc2d105ae2d0a168c2d505a22cca16ac2d905aa2c9216cc2d905b63b1c7628afe85b7002c58642d9859e2c6a16bc2d105a62cc2168c2d505a22c8a16ac2d505ae3b147618afc85af002c58542d5859e2c62169c2d116420b4c16a8ec11d7e2be216ac00b160d0b4e1678b1485a30b441698ec31d822bea169c00b16110b4658b82cf945a2c4a005ca29160900260048ac100150b360048abf00150a7e0048abd00150a760048abb00150a6e0048ab50015001e0048a97001500160028a55000d0a660028a53000d0a5e0028a51000d000e0028a4f000d00060008a4d00050a560008a4b00050a4e0008a4900050a460008a4700050a3e5178a2b14810a365168a29147d0a2e5158a2f14790a265148a2d14750a1e511800a84ff267c005427d91d6002a13dc855000d09e6429800684df21440034243909e001a11ec84b000d08c64248006845f211c003422d908a001a115c825000508a64118002844f20840014225903a000a111c81b00050886409800a84371b2c00342038d92001a100c6c5000d07fe360800683ef1afc00341df8d76001a0eec6b9000d076633f800283a319f400141cf8c22001a0e6c60f000d070e30580068383181c00341af8c0a001a0cfc601000d06762ff80068337173c00141998b9a000a0c6c5cb0005062e2e480028313171400341878b86001a0c2c5c1000d060e2df8006830316ec003417d8b72001a0bdc5b7000d05d62ca800282e3164c001416f8b1e000a0b5c58b000505a62c4800282bf001c2c2800482bb001c2c18004829f001c2c08004825b001c2bf80048253001c2be80048243000c2bd8000823f000c2bc8000823b000c2ba80008237000c2b980008233000c2b88000822f00242b7800a822b00242b5800a82271584004410d8abe0022083c55d001104062ac800881f3155400440f18aa60022072c54d0011037e2a3800881bb137400440db89b6002206cc4230011035e16e800481ab0b6c00240d385b20012067c2d70009032e169800481770b4400240b7859a0012058c29f000102a614e8000814b0a6c00040a385320002050c2950001027e1498008813b0a44004409b851e002204cc1210009025e08f8004812b0474002409382360012048c1190009023e08b8004810b0454002408382260012040c0df000101de06e800080df036c000406d81ae0002035c0a5000901a6051800480cf02840024065813e0012031c09d0009018604d800480bf0264002405d812e001202dc06f00010166035800080af018c002405580c20012026c05f0009012e02e80048093016c002404380b20012015c057000900a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa4c044807088930a4c2244571946603fc2ba456f926624d42b8856e8977002425d467b8526137a272c00909c919e64bd898712e10a0e13b828288ab0a5422a4469852a11a22adc635159218ea24cc3fd059a12642ad467782aa29dc0ab40a7852e029a33ac007103119ce0008826853b0a744d0429f853e281a338c00510ad19be166855a8c270a5c309466d913228da335c895146d043e3578a2d021d0a8600082a0871302341c44669912e28da2e3c0030b8d10a614a80e085370a6c214466785321b32332c2910059048e14c81228c4f0a543404207840e28ca104c2091465082e1058a3286570cac51a4563859a2872199c33314690f0e1948a3487470024512431985261742167c0090ac502b61e180ad17d62f843318be2815b189c1d18bcd059e0e8c5e68627015a0c645df8ba7073217d416e838d06a2181c1c58b3914b22cea167cbb9177a0b3c18c40ad974602b45d2465783621936139825485ef0bc417b82888c971fa42f1863680fb01ec03e464998c61cbc632463d886e0a22318c0090ac50dee393837a8c5f114c0ef872b051d18ae46888d91489181e3038b4c87470e8c5ea45f98bf23a42314c5f91d1d189e1d18bd685bb0b745bc45f58bea2e22310c98712e5124610a8213051a0ab424883168c3f0b8451a461d83ca29ec0f446119cd62644736460f81e602640f3460d9b060cfc6c2460b9baa23146eb46098e7a06b414785a5800a0a322cbccf504ee33ca261ccc519523282237c8d3148910261f38a6907e10fd62618a34876f118c27c43a586a60fb21c7c3ed15420f9a1b0ca3505c2104c2d2434d918222f4522434587ea10241f8432f826a096c128412b898204ac246427784ee28ca191c13504950b6e4c7846e85b30cbc51a42d58dd61bb414542d38522165a168c6e70dc20a2a066cd83068a3612005c2d30c120b4416a830118220b641d2838f00160b6c191834d17e22f845f98ba306c203345d28be30c4e2dda066cb7d172203345d28be30c7a2e1a066cb9f171a2e745d98bc5019a2f621c7c38f175a0edc0b58bc0874b0edc0b583a5178a2f6c0058bf28c1304dc61d42d3989a312c30482d3187918261808c0d07ae0f8c1e3c13718710c061e3860907462f6c18083a5178d18265f783a317aa2f345f68be314ea2f821d1c30117862f041b0831985ae2ea2180c2d7071e2eba16bc3a30c12182c18083190c0e0b5a305c2dd16f518262fa8b8a8c0f2d2c2d88b488c0b34040038d028c0734f40028d3e8c03352c1768d4c8bff380c20d8e048bf739842558e628bf33a344ea8e8a8bef3ab41668eae874f3ad40048eb6874b0e3c5d983a70bea0c8c5c7438f874a17dc16e838e8bef17d45c64205840a28ca2facb85011a2e1a2f8c2c105e20a822f7c6a30e3d179600082e70bc917ae504898112dd179615382a08a9f10041fc854f0c6d177e4bf89708bbb185c2ce85968b9f21c42ed85d08b9b1abc04682048b9716442e4c6150c2e0a2a2e2c46f0515170e2f0829310e2179c26f45c1846208b42dfca370b762bd444c45bd920a2bbc48345bb912228da0efc71903be1c722dcca330a7616cc2dbca33011e16d6043828c8b6728cc08185748b5f37546eb83bf11b628da2d4c9bd15ea270a1c0c363070108361068a328b4f201c32745a5946a1094146803f08f9166e4f989bc81770ea405d83ae8b2b04d424e81548b2707740ff871a8b23194c0cf858f8cba0a3a2c6c0bd08260faa248c2110426085c14683470922290a0dac1b3036a0a222c5c9d11389162605e83ea8b0f29840f3458581de063c0ac4583842603bc0f4458182120812248c49106920c5a224c1b500e1111e22484470511126e249849b148515fe51a841b066515f64e885768af728dc44b8aef1131067e329819f0c9d15e621283108aef224c51b45058a0a10cc27c45758426082a047c2050412023c2b9c215051915c63378671148915be49c8935126624dc14786690cd629122b6ce451276391a2b5c457075615a646b856791ba0a3a15fc2bf07920eaa26cc53109b1159633a867714891586042828c8abf24fc49e8a448abb1cb427a45599d2614fc74a455799161dd43bd89be8aab1c84562871e89fb201c27e45538bc2147451b454f8bc228da196c32d146915366348c7e8a9732d410c8cb68a931b3c23745478cbe198427a4545913628da2a1c50d03cd14f631f86470c6914d631f86470c750df6260837c838306740e086548a6739d414e8e768a4f2a3c12543bf9baa0efc6eb45239c8a391c4a08943051d14864e08aed138914761f58aab07cd144e6d38dbc8a17383c14d8e1089f73a5c27d450186ca0f9a27ec7eb0c32284c36d84cd0fc5133e27a84ce89af135c75044fb89ae3a7a27bc9351266291220dc41b146911de36786a908ed13d64f689e5148913c6278865489e70934545824889e32b1432b44ef8c5218b432a44e5941e27b44048a2489c31b6c509897289bf18542e844dd8d1e0a3a26dc7290e4113660db84f889af3a6c14f8e9c899f249c11e892c899b1d843af828a894b21dc25244c98c5618bc32a44bb941a289225bc8070c32193a259caaf07d112be36d89728333066414544a590ea0a2a250c71915be1c6a244c63315a218c2230c461146d11f651a8331153e0cb2198c331146911ee17282df051111de14a87510d0e)) (q (ReplayFast.packedGroup 6 0x1ebe6b08d768f5b25a44df419798c6065c63247ab9baa0f3c6eb47a98a760b241d48ab307691e9e351892d04061c823d2ce291c711e8e41c828e8f430f1c1f1479f98c61cf463245698a0e13e20d7cdd50ad2375a0cec1af033a19a20e1c545038615da0e2c1c5038e0a223cec1b903760a223cdcc630e6a31923c9c6df0d421bac6f786ed082a1e4a3ccc08d07511a0e14586830c4d1e5e6e68de08f2b34741588d1e858b0b14150412382460a323c9c7071c421e3c3c8ce2d1c7a39323c7c7150bfe135c35683c709f60f8a1f6c3ed154a0fa2367c6cf0da60a2a3c6cc9319511e2e56386388403240410089088f130924541824e8f0f196456686528f0b196c2f686548f07125c0954781895a12323bfc5e30fe618ca3b6c7eb0ed91df635789268ef71bec1d4454f87fe196c2a742b190620ac451b4779893a00e41874777840e29f410447738fce1db636887e28ed305140a3838081ff28cc10980ff0e8104c609882888df70234045864e8def09c412a41cf8dee1bec48041cd839a073c33a40af886210bc144407586ce02bc03a476581d20494214476386222a6c18a475d9466085404382068eb7178432d86368eb31a441474757920e09bc48047558a6214fc4de474f838a03823a5c289036a03823a4c93712720a3a3a3c5e70ba11d160c98743806e19da3a0ca330416299c10640b38db625fc4bb403385d202cc019463d886a18f2397c53114651c5e16382a08d6b0aa415046a7820a10a2352c44508860a22224c18f03260a3203ac08900ea112217dc26701d2054a0a1c9d1137d00ce01981430cc90be617c82fb05111a866f08de3077e37246d58db48d3f389c71d44039c3a37ec201469d9bb237aa34ccdb11b951a5e6d88dc48d2b36246cf468786de35ca342cd5d1ae518066ae8d788b2f165c30046099976333a302ccbb19a9180e1ec8ca48bfb323c65245fb991e32aa1e8c3d118fd01160228c5a8bf3310462d45f7808a31522eccc4118a90f961e986a71bb50f4e1e986a51b8d0f4e1e986a11b650f4e1c6869f1b410e361c686051b150e361b786031ae90dbe1b7838d07a60f94692436f86de357a1c6c551071a1a7467345518a821a6466845418a821a5c65e454187b21a5465343d987b21a1c64843d987a21a1464043d1826e0f646354137808a0f4462b4045877604dc621402d801e0034148804508f600b226fc735034a1822269c8770bb20a4c3a985f309bd107e47485fc80ff107c03f445189a61142029c4d300a504462a081108a33154428c42b58aa20ad216bc2d70d690d4616b8bd106a217ec5f443bb85ae0eec2fb8bd28a6714cc2fc46ab8d5617e2358c5330d611c5635586b08e27390c729470d9c82394a384ce431ca11c1e7208e508deb388c71946ed9c4638c2375cdf308411b7e6e98de68dbb37446f346d99ba6379236bcdd11bc91b366d38dbe8d9736a46de46c99afe3652363cd811b291b166c08d968d870f746b4431d99b60c72360ccdd06391afe6588cc68d7b32cc66446bb990e326a35ccc891939002e0058c768d6f002c63a46b597a20eea16bc6b505ae2eaa35acba7177d0e9e75283a687c73a8c1d343d79d4a3aa21e3cea31d5102b60568c5e871702b462e400b815a002c630430187163112056c6b5078e0f8c1eb80ad0602303a35ac38b18911ace1c58c46874f3a9c1d344d79d32135a2fcce890bf11ac674385f88c533a1431446ad9d0618a2299ce5f0a651aae72e85328c0f396c30345ff9cb2181a2face570be910867008420882b37fc20a450b9bfa142c2ff8e088a17142c70a46a79b861a966d786a19b3a1a7e6c386059ae2180e1b78d5a87bb34ac1ee43db9a520f6a1eacd2707a9180669183d286df0f9430086031a420dbc69946038c063502300c6011a9d0c76677831c878333ac1e0439999d20e622cbcce507190f9634e83e50c0a338c2cb8cf68c0b1814682469d999a1a6665c869799461a56646868798fa1a1663383d998a60f4609b8c3e87772f9c1a841378bf604dc1ec83d1180e2f941dd4137826e30ca2fdcbcf0bef2e9c5dd42dd96760b72211cb3905b90e9e21183a70bee3aca1d3c3a71d75108e21185fb0bee3ac22fdc3a71d7114ce2998e730bf639a2299c5331cf9181e3038e710bf6399a303c5331cf517d62fa8e6f0bf639922fac5331cf1108621085ff1c1910862858e18882b10542ff8e0a882b142c70b4403880617fc70344038a16384a1eec3dd08060dbc69d44038c0635221eec6011aad0f6e1ed83dd06de34e21eec6031a8d0f6e3008d5487ab0f541ed836f1a6d0f6e3018d4487ab18046a943d387a60f541b78d3487ab180c6a143d38c02354218ec31d07a6165c67f43d38c0a34321e0c4210782165c67e43c18c0a342a1ccc4150732165c67d43998c0a34221c6c403071a165c67c438d8c0a341a1c5c38b07ba02b460583d4871704dc61b435186a20f6c1e983c118110d4609b8c3485bb0e642fa82dd071a0d441c586068d031a2c3a886268aa737e42008df6827b154c244408f811e28ca070c295027a041407045d784b603d40f3446f9baa375c2d7846e8ba30a4c2eb85d08bdf1c9c2f742cd859a282450e43a587f20e922f8c0010be119fe14a843101d6038233ec3ff0a9d173e14985ce8bbb0a4c30a85ce8b0f084c07785870b0515d614885dc80e3) (q (ReplayFast.packedGroup 6 0x936293824c923b100433448e985c223a2249c4930f01246e16887188def06c437b49118c321f8a487c50b121b37746ef860b1b821a5a169c03b05a52416417854491f70ff452148f98b1e196247bc25d016a092a474c3f907e1225e41088968ff302d43fc48c98bc2196c31c480b93a21d2440b88610d1e202a21fc43f08821cea14fc9db053d1af635e8cad19410046008801507020b0420583a88ef72f3440d816a8deb0d8c41346ed8a621dea375c6eb0de9108621086f487ab1084376439987320f52421c0ad18e51bd642186f487bb210c71743db87b61e541ee8d6a918f0f6c6b3488387b6359220acdf108291cee05f88c68e6f0efc51b81af0e761cdc2374329946a24b4494899705960ca2345c12d0d15004e00988c8905720dc41546b585ee0a2431e86b4907b186441e47f784ba02d40a086f68f7b264c4414575825a1ef228bc7e90fee04cc126442f93a226fa1afc9d50a2d0bc617888e886ab110c1af42a98b5a15d20e3c43506aa0aa42f84071838e02fc1b38070858f10bc1b182c70bc90ace15882b28bf31acc2fc48f5887e23c6220828891db1d344df48eb895a12f4465481f90d227cc40f48e9887e0b0a471cdef082923564c781de919b011c33248cb84be095c52148c98d4a0b0a463c0c105111a2e3a486911205189e34586268b3f20d42cf830e906b16b441a48c5847a0a3a433c8671076225a45dc805062d158e4f08562916f07243df48b3887210ec14448b1851609dc13982710b5a0b440ef85ca9157096c0f248a98dd61bb244fc13707a215340cb8c4e80bb017402f81e4908b3774285c8451bda142a3bbc7771465226e033806b03c901a6031806903c9203631b8ac30c711c9e39587268fcf38947148e3f0e261c5426b87e709f61ab440685fe913327742b1482b905619ca44bc82d0ce51a7634e840282b7056c52d8158912b1b844c78972912704bc09982889123263c168896c911f034c146406583c201940f34887995232fa3c8c8430f21220e40784ba8ae7084c2b9487f9312264c1a6435f86be141615282df05850d5e1ab85310a0921f63a4892c85b328d416c8a9d06591ad616083550d6921ee4f9858a8da728cc13982170a4a022c10445758da615d22c0ca330a7616023ddccb50f7632da0d5c31315320c420d3c1a70356290a43cc8431c591df63be842890ef178414743f587ea12e44f9892e90eb176c416828a875b0ebc54e83ac8ac30564026856090e70414102486585960b24431c92f15b624a2430c9d110b5217e21283128ba328dc0ce85d090bb1fa42f1863290b7240c56a890890b323743a4885780060f24146457985c615e242aca330416298c103485393e6271a0ccc26b01d201320bac17504560662247c48f0f0106966318c65034a06b414648518832022c1d4458f8cb6163a049c15301260552155c2ab062d213e06b828c8ee7201c3b9484d8c3618da425c0f5109300d409981528f270c3455183148d370a641474611946e275c34d4545946e151433545538c22154c70d8d931b4a36343c9478f8c221e3a355c6110d551bae2a986ea8807386c2a984028beb18442fa450b8aa6142a359c4230d65165e3ca859686df108c3ca82dd06de35e21eac79507a9150621182dd0a8233521edc79507b51b0e3ca86c28603108c180404585ba108c02240ad884602b2343c2dd08461e54343460388460b7430143d385ba1e5421183d2871b0b742118795071a367a2fbc2dd084617da2a8c42305ba1542423c2dd0846150466743d188460b741e8413788460b7409b43bb88460b741dd416b88460b740b543d988460b741ec8caa8d77002c35d46b980161ae238ac6110e2914ce30885328d63184435846078c22181a2ffc6110bfd1bd670d86f48ddb386c37644158aa61052210c5531bea1082422ce1b1c3d210e70d8e2090830424214483f85120e0416383a8907b1fa4411404d82a601340ac413f827604fc144410b8216082a41ac6170dce0b4a419c145028e0a22418c54b198520a64bc897d14891ef60a785ab0b211eee3de87bb051d209e20583e6904b201414d8a429047201c37287e2904321bc438828a903f27444e0481d931e25ca175c2e705d60a22331cbe30cc62f8240dcba30c362e9216bca371b5a0efc16b4819811a28cc29f8208902f1d24483481587160a2a409c141102309c4128480d8ada3932405c82f051d201619c833b14850af621282bd06650e0e418838300f615da401ca350c1a36423ffc60d1b191fee26b86ad09f61f9a3fcc2e90fe30ffc259c4b307d51ade205835307510e2e4e8882d1201002e21186b70016065c627400b8716002a211cc0301ee301216ec42300760b723f3ceab074d1f8609a87df897212323eec649187900c6018849701ea054a01ec8dd0b7500be01e802f0cc908f611e892c8ca30b2420583b2830306040c486508fb319740c386388fa72b1c31a478b8cbe1984522469b946e20c42f185768a8b2b242a24647881628d231fc65f0fde18ea29ec63f0c8e1e2c29e468385160b4434d868285870b0c1504405880a238c51b47d1806a199211ec23d124d1f3620584088f93274451b47939b4636ec6e6879286870d0c14647bf8a5e13e2393c727051d1ede17582e703891ece414867286a3144433742d79b6a37246ee416b85ae05ac1a847b19b1a) (ReplayFast.packedGroup 6 0x26fa47fc42f06ca136451941f3842a15cc04c80d501960c4c1d583b3006a07cc214838089230c5c17e80d50ae5099610888fb05fa12420c8c03b0e16054a048c47f090a121c4c78113020e02442db82fd006e015c4bb84050cee1c2c319409d84ca06440ac4007942603d4241847f090a28d425e8823037e28cc003807b1446117c0f181e1013a039413488ba800f284c242847f104606fc51989eb0ef228645198a35066e0cf42b9833f06720c7c0df8a130816162c4f689e50bae11fc51a86e5090e12f407a898f0a2214542868a1b000e099447f88df11c220a427b8a45053a06a43968158944714442868a290a1a144419c8a23100928a618b83f711f6288e42a82650c3923fe4e88a130c6623fc2bb822502de133247fc9d112ee23fc2bb4a1d93e6162a50cc317080a1de450e8312941f0f7c1874a03900e246e2d6891a8827104c05e83e6936b101431949418d4624e416d48bb91f622ea016c0350059243e2f187e90c32163c31d864b007620c6202830e8ff703ac21447e781f610a23bcc3ff0ef10e3611e84e3103635bc1c6478f87de1ac43fd477b81de056c04b81e68d730fbc71286991bc6238c43c890f0fcd15662d5873d1321130e07b8902882f18141cc40d781d6129c0a9409981ae026414640fd882e0b3a071c0fd01c610a2204c53b14650fbe2ac8a32877708f464286b886d732bc26142a99426270a11ecc79037e31ea117ca33194232b441841d18d5e1d020c5c5730c3902ae4c7823d03a2288c51b8a29104221bc4da818b045a02ac448849d106a0aa401d813506d6283a055c98f047a07445118a371452208437389b50c3e0a444dd8e7f10d237041b483ef0d5e36ac6f4822f1b0a28046eb8a33037e08b474a8a351ade356405583f108120f9c1fb83fd08022ee42dd85e31406206c2718ca10d6602b463c8c850d72152c35f8c8b192e32b466186c10d861b2428986d70c3e263c0af814f0a4638d400280bd017e091c120823b179a1d043318573008a2504641888719b226744418d7b1b2236946dc8dcd1bc2238c21087070ef612ac4ac8e5507761e3a501c81b1402375c271822f1b0a263c11e8ca10d6602b463c8c850d72152c35f8c8b192e32b466186c10d861b2428986d70d5e08b466580bd017e335c5e6899d0cc6220c0228d7b128236446418da5110e36e466983991ac235dc6c68da31b6a280c72a8959027218f449b890b10ca03dc2f28a190e751dee09c89730c7a262424e8781097a21521ddce4d1c7a21e4712897f01ea0132055c81b0ef602ac5dc83ba81570ffc0554a29944628041168544944f10ec21c873a944b0c8418b49eb8a6227aa0d5c037067a06aa0c5ca01045a066c0c5866b144724a451a4a2190f238f209cc937121104c609c8130943f18242cb4a039402375c74a8dcf1bc2238c21089810a1637746e48dc11072280a50ec03b0c65286e1718805148612b41994091812202643a04a19906610a250bc6970d39285649b885a86d703dc07a836a941f096c0a942798762299c1d9422f845e09e443148879916152c6498886940f06fc5768a0584e602f43c44a03926e218a500c23104f6218a1f7c40b146902ae20980ab07dd27fe51a84c105e60f0a09bc81b179a198c09b420d8ae608324fec81b077509be64a8ca912c108b6116826f10c52576045895c93f7220c6bd49f7809a15ca4fac28913e302241d449eb88660d942b443bb8cc60eea4f3c1410ded27861268a3290eb28dc2a288750af5277e4c7897085b724ac578892c830316ac16d8453051617cc0c049dd84b606f419149db809200ac18949d98c7218dc406803b04d6054a47dc3f711f51a6e1e488d70d352146164853b10a1273e1cc8cbf19a5269603b820493430ea455483aa84a7096c1294997932e26f24cfc273133306c4128493580c20a3233fca370bc626621e0c1090cfd0e664218398863b210c35e8caf063a330c3618cd70d920f0428988830dae35ec4548d910e0e369449a878e8b2f210c2cb499d90860f02360c8430d81266e421831c8d0f210c343438d90860e324ccca3713ae15da4cbcae71389264e4e4878a8d371a6c14649918dca201c38e42b7856e0a824c4c63d092a1232042c085010605624c0ce3507ba38f4389878f0ada39324bdc2710491016602c805b075101861d9806107510be61c0828905f21c5a4bac25b0ded1e464eb886913811b2e6b08d7d12de1b146d286cb1b721b5c6e688a91bc21c1c47187910f1d25be6be880292cb182c6e049618a9632fa1a1c5030cdd03366c18d85019a0d0a429c9d110a521de43b8a368ee71d343b9490584ee094243bc87708c122fe51b88bf12091e8e43e87490d461e8c497495f8e9220e4497495d84e6081242ac2170422290a081ca330426040c42a494f8ea21d4c145494d931e11fc4b9494b86d226f24a4c741042616da4a3c8c915861d6a421cce104d6337a056c843015a251462c40ad815a31c24a2cc6318ca2a2462744e39b360da46cc42b9946a0aec1d980d3066102760f0809d03c506564ea84e31385029e15c82a080f306540c88a4280d30bb41f4405d851a15cc03c806911360174053494387f20abc17e494198da192449149359b7239346e68e3d1bc2238c43c492986a6102c4744923987a17e46368c6f032e313c2ec491f924a38d2293c0b504c2)))) (q (q (ReplayFast.packedGroup 6 0x1c6435786ad0b3e0ff41fb856a8d5b28cc576875f099a225c41582cb1242163c2c586590a621e62077c75f0b6216ac2d684cd112e20ac165858f051e0cc414b85e1084a03bc0f94645900e274449c81df06fa16b40ff84cd105a240a307c1c30e9115ae5198855037e09043a0453d825a05741be81ff102d0bf64038a330e9a2bb424889d1037e186c23f8485131e21a451a89f31282162c055858f09c61de41ef84e905fa0c3c18b802500760cdc231855b0ae603a413581e689c7263c0d4840507f211d225fc4c11469124625c8a34850b256c1c582d085071cd439e828e822316b4145410f8506043c088828488eb22fc4a0887708c3163c2ba85ab08bf2b3432c437386e20dcc23180e90e95108e07484288313163c31b417d82fa062438e410793b2090c2c74007800e06c45194007820e001c243825b0495100e1c083e685ab156c01d8265906218da12cc369104d041e08381b11465041e51a810710d20da413285e3000e186c241847f090a121c20585f107e21cec0758429077e09dc1288a3307fa09ac12c80fb0122149422f4107820e06c45194107946a28cc16a80eb000e041c19742d58182120c39d83810be1041e20189691412259c08382650906121c242847f0fbe04ac16a840b0bc6275c06080b50c36263c13b823308ea0e041a983df052a10a42cf86af03f603ec0fe87190e4216ac21189c10f4e249c4a782cb0446118223ac27708161f7c09580b50c3617c40f9873b08521abc0fd81fd0e420ea41658927125609fc2a344618ad61512211c9ad0bc60c3c211803b051618fc2ee85350a7a1fcc46f81590e7e13d2201c007020e09942418487090a11fc3ef811705aa178c4eb80c10c36271429f840304a209ac1318475070210a407d846088eb001c243840304a209ac13289d7020e271429f8483090a11fc3ef82d50bc6186c2f8873b085203ec22f4461881628640488425063e0f2c04383aa88bf102c50c8425063e0182201c26513ae041c4e2853f137e1d4c23a8483090e121423f87df02560b5420580c1131e09dc201838106a60f7c21486af03f603ec22f842305a1117e38c85ad08460a2a201c0070a7e102c2438117090a120c23f84bd092609942f189d7018217c40b8873b063e10a40fd83ad062e10141fc84028847275c18b8425063e0eac1e7882d0a89100e47d83cd0cd105c60b883a903f610a216ac5e313ae120c23f8485090e263c50e89f312ce270416a894f0b3e20d42cc840507f2250423042d5800220ec3be873a84cb09940d88a3284cb28d4003848709060b541ef847f090a28cc08b8264877f21bc4388369090611fc2428487131e04ac2f8873b052a10a441086af12350c9639a815885ab28d4003832f08fe120c24284871466045c07a85f10e7610a40f685d70a1a14440484265862e0bf419b85730bae1434288809083e7276420281a9944a0fc2083c1bd06ca120c0d44099852a1aa4083873a8123124c25e8091013106a62b4872e822f09641368250821b190c2c7864511a9041e49382cb0541039601a8665064a0c4a065c3bf1b55027e26b84fb0f41027635684fa813323ec18b4091897a2012003c619000e1fa43a68a131045001e50980f50122096c003847f090e03740ac87eb1045001e0d48091000e21a4437887115ea0da450980f508fe121424380990a22141c286809f0fd6056404e8a33019614fc15440cb85aa12144c780cb097a28d2065c407022e201c50d409f9426208a04cc48308fe1214243845f0932183c0f3806501ca208c3f58159009a027c04c828d080e032c0868107076506a60d88a3282e30a8402c8288813b12fc04e84068123120c24284870122124c51a40919466001c43784cd037e21a443882d506d203d4241847f090a121c048826b0fd61f040a98159009a00ec0f985110a1a20d4241847f090a263c0b88a35025612f438e81a9080d0246519800710de13340df887105aa0da450980f501220994242847f0b3a1f1451a426584b628cc23f8485090e054c01d87c51469024612d847f0906117c2428779146612640f381e101ca124403d8265080a286431980d502de02420f9c45f0932079c0728265021a041c0f943ef89c60fbc36543e587de260211ec23d1036227a16ec4e3103608f442184030f2a0b7421183e51bd50c7627183ef0639154e27183ef0aa51a56271869486df08f440d884306dd150640d823d0a811b3627186cc8a27138c289404590360112343c81b047a1a1a301c81b047a180a1e9c4e3047a206c42183d28bef206c2fb4551903608f42a84847903608f442343d1903608f41e8416b903605aa2a6c23d0a990f6611e881b07b11aee11e86ba801708f40058c871939135e1f784d689f70fbc27d4a2989c6368a511c23d190926d611e8c8291ff138c6d2440791f6290c20383f08f8b1de425e8a23081601ec4da83f0800f120c2428487000e124c51a400791fe001c243848508fe284c13580f50fd605640df87c5146628a44ea85110a0e143451587c1009a263c4e2853f145a28d247fca13090623fa50dca3310aa28c452148ff943623fa516ca33097a0994516831711f628c604d81a9041628be3578720945b201419b809b034216da515ca33097e059c0b189c504ca14fc1054a29890611fc242845f03ce12640728265097a28d250dc9d50a0e) (q (ReplayFast.packedGroup 6 0x2472309c5e313ae090a2f8ca130ee5167e1628aaf00b50f4e16e83d31b82182c34e453d81fe16da281c9e5138913a60d88a3289c703b421444d984e602f412444938b3a2082242c4cd10450fa62d0865d0ab50f8641b87b2877f0dec14785ab0c5d0e962c7855a863f0a3c3a481ff0b79043e627810e804b060c31b4007804a121c519800704b60932003c619063e284c0128485000e050c12c8a34800f28d40038a32820f00dc146400788161214241847f02561b94243802504b212f42498007131e1de407283e707d60e941c0840507fa0fdc07488550e9a06fc4e88645020e01ec12d81e886e702ec047431f946a0d94242802508160f9a17ccd6f146a356430687b0858b10141f44221860e19da087c5f70589024622b85e10af5016e20283ea804b001c30d80250122096c11080c1017a02d44e883e100b6120c23f8485090e263c1b98a1312d2255409c8365103e28cc1c081b101d2108c19782f90d5e09dc08987190e4216c42d5831f021e28d21b9c36906ca050a110c02501220304519848304b608841b48a1302860dcc51943a3900e0cba0f9c5f310d619ea0ccc0c10f3902460cc825b018202fc05a800713a2186c241847f090a121c51981b1065e02444b48955027207cc51a4091833228cc0d8832f04ee00941d18a351466120c26c84ff0a0606640d88487022e11fc2428090874710bc1df8a3483e709dc4e885f10a7a0a242c780e9084607cc0f6807b0bc607a217cc47308460be2110c1b1102506660128a1313a2201c12284e9146614fc30d80250dca284c41187eb064a120c23f8485090e263c1d18a33048a090406080bf100e28d42f8840b04420a2435780fb03321c6427185b689d3271c51a83bf818202fc24185f10f820efa271c5b10571027e2998629013d12463d5828d07eb37541e48dd68747130451a4221848a0882192c86910a50b162a687dd04790a166b78a351ac635dc3ff422188461cea0c0c8e7074502666ea8dd70f56215c0d74025946a06fc012832f022609dc12d809907be0f841b4871d017a030405a849113a2186c241847f090a121c4c78285064a138c38e847f01320f7c01280bd090a186c24880b501820f840df832f04b60a142cf827713a2263c4f9894110ce02ac2c78795141a28240c087a308ae178416a87850bda184c47288b504420b12192c353070203a421486af0e321c842d885ab063e043c41789370a8a08c4495410f8b1e0a3c14b85e105aa1be40268159010a0a3404d82bb021e0cc40fd81fd01a60eaa18fc37b06490b1627b83f4830316ac22f8180850b0da400381bf090611fc242848712d20a14162836913e6162c2748463146603a40b842c5870203a45198429097e03ec0fd81ed03d2019e18b831f084a019c1d541718efa10a204cca35004a030405f81bf0906026439a85f1051102660b881bf004a0cbc13b825b0e3a030405f80b50922120c23f8485090e263c38881bf004a0cbc27180bd018202fc05a849113a2186c2418485131e27cc4a08867015602641628a328e2317c4205828901d210a435787190e4216c42d58a33037e10a435781fb03fa0ea4165892b124e24e44d6872e850b1d4c2f189d108fe12144ad828502721e643b7858f05a90b162c7848308fe1214243898f03b2176c0f980e90be20a220ecc277051622c42d6845e82e328d40ec871d0dce208400389d10922256c09c86d512d206fc012832f0226096c27180c1017e02f405a861b090611fc242848702e209dc4c789f31282219c2c782d10bb617cc32c8711124e07cc16287c082e317c4205828901d210a40ac804d010a026c08784bf02e21f141658897129d1f1625f817103f607b415d83af03d2019c14647c181d20a22271c71d004a001c241847f090a121c4c7896b12b2138c1f08a3513a204e406080b5037e186c197825b04ee14f42c78a33070203a421486af01f61c6439085b10b560a3c14b85e105aa1be4026828d05760cdc19844e3804a28d406080bf037e120c27185f10e6a0a22271c95912ce25ac38e8025018202fc05a8491000e27440df848308fe1214243898f065e096c13b853d0f8209dc05e89d10c3611fc24284e28f8317c4205828901d210a435787190e4216c42d5872f14651e66096815d0d22205a3cac36906ca162a3bec1ed03cd1cd619780e904ee0efa09cc82f02711cbe21486af0c3612fc0b880fb05720b2c49589370e92163c14b85e1051a0b5437c804c8e3b130451a46cb905e163a012c0bd00491ab64a0860f917e21da01ec5e1007915ae1e7828c897f14fc298858a81df20b42bb4025946a03bc1b4898f000e12fc3728645100e2bb43af89d10c3611fc24283df06ca0d4c2c589ed004a25dc2cf8779061e25f44bc84cd0076151c44b882d1056156c49085450fca1c6431582fc81df121425f847f131e12f4241848709261d843af80ef10de20840d48a0307fa0fdc357856a85fb16ac147402587be263c3728645100e28cc4e881bf090611fc242848712b20c3c18b8025070203a421486af01f61c6421285ab0b5a0a5c266828f105a04e2077c98f000e12fc372864505fa102c25e8483090e121424988070c3611fc07784bd0906121c2428493097e201c372800713a211fc4c78959125206a420283fd07ee15ac35787190b5616b4266882d0c1e2422077c77901de) (ReplayFast.packedGroup 6 0x266c3618d6f0d92102c26284b1098e370421182e114663284117895d19ae2f344ce86631106043c6bd826f1b22334c47f83990d9a0be45148dbb1b9a1b7c2c28dc10d4213a412d825104da152c73f860d1996356472a84ab094e12a452d8e25062a162c21783d5042e245c2de80f70aae1dd40f385fd0a1e18246d585971b6a1a1434a8de90d71161626f80c101c9137e1648381058627d2125c4df18c90226033846d146a102c164898f04961ba4099812f12da0d7417683a900260224519424b837a019c2398465146a096c211836505c20b0c39d824a86db0db44f8401386ba004c144455185da1be21b9cd8d14510d1e4eb8753137d019e51a8067016a0c6e17087f0861b0c6c18642e585d61be20d3c34710a905ce02f806b0759059e1b287cc81cb0b9407241639baa375c24883cd078a069a033c37300ce058c5098a3502e6102c52e82e1031d03465dc80d1026d058e1b28a3505c2102c1f8850106e6297451981b70a62058c51a840b05c2063c1b28551146a0b84205830506620b040b345518f62102c12d812702ce1614160893482cf1cec07481668a9b153464a4173946610bc25f81bf02e502ee3bb80bb0ae505fe165892682e705fc0bc81730dca20744a484ab0e890dce0338c3d060202b41dd8a23177227f449189b519321af44c786e514661544033837314251546509896d0c8a3564650822f110e1b0466c86c3133a220c4fe8923136a221c64582ed1cfe152c6f48dc11caa28d46b7840b125218346bd8dab0d92364428988ff1b72373436f855104b606c405e864d071e1bd434d4551946a18346b78d59189e37045e68663021e17f4302839905f228a46da86a11b92238c2a883e48d370d9c44943e58842142c1f2437380ce263c51986e50c3225cc255861f146a1ec41b28a3508160e3c25581b70a621b9412d8247017a09044038373011a021c34d8531036e008404289488d370a34002818f0b62235447c45c58a9a17f22b3c35309ab0ef42da44d1881628d21efcdd51bae1eac18e4351881e02f41c7406784b6019c0938a33036209c412842858bea07c631484fa80ff14c439a4067946606c42a5807f146a019c099812f070228cc0d88531050a1cd40d88a050a62152c72a8e2513a215b461e8301015a0eec5118bb913fa248c4da8c990d7a332c4cd8bcd0cc6043c64a836b19ae26741ed8a35081635bc6278de91c6a37046ac82e10c1a24a41c7888307e21b246d5873b1af6101428982c11b220ecc47f8db91b9a1b7c454870703e101fe73f8a0500fd0c9e6b18d7680ff30f418080ad0776288c5dc89fd124626d464c86bd1996266c5e68663021e32541b58cd7133a0f6c51a8d6f189e37a46e08e551ab2183449488830d9236ac6bd85131b2223fc6dc8dcd0dbe32841378cd307320be45148db50d423724471842107ca142c0658ddd0d2a37546eb83f500fe1a1218ec8dd0d350a16298840b017e022428083270751083e2f088dd0af507c66d58a350c1a2ee44fe8c3d0bb2248c4da8ca10ace1f04107411385a2171203fc59711ae0f643ee40678ef22ee412d8a33133e2f34331810f036209441368113189e28d412680bf00ce01fa0f7cd771b9207ae6c68a291b6904560f781f107510376026828c80cf0b84033407f9cfe2ee44fe8923136a332c64a8663179a152c71a8e551c4a15b4142407d80221cea033c0f50816263c253892902b61ec406e84d106a2135408a8525042e143403f806703d601f41ef801d079616d2142cd6f146a37a46ac89290c1a36ac18e40db850a28a2033c0f5131e0c5c25380db0672201426888550a1a13540f5807f00fa007404380668ef32ee412d8a33133e2f34331810f189e1de20cec65b033a19623bcc53106ca096c12680bf0362030439a8c3d060202b41dd8a23177227f449189b519321af4665899b192a0dac66b899d07b6267c2a58d6f194209bc6698399118e35ec362880311fe1b342b68e251c6a28d46658de91b823954494860d1b5636e46e686df11521c1c107cd6f1b8230f46ac82f9145236d43508dc911c621e471e8e4d0bfe14cc26b87a109f618a42fa8e491c7238a428580cb1bba1a543d583f50d0a06943ee8596832716ac38d409b8226037404d88fa82cf096c093815a82c7059c0b1418f946a0aec19b833082c728d452e819302c6063c3be820f010e10943bc828c8fbb1e8c30443d998c631940d2829705050c7661e8301015a288c4fe8923136a32641b58cd7133a220c6bd83bb0d7a266c36186c90a26370418e85530f560fd46bb81a51ac20f644e747c584b6212a2b3cca1146609bc443854d0bc61e6c3cf857b0486159a2dac3b3075e0aec2da47c199a60e623d9c3b300c2213a3d8c037067a0c4a3d1cbb9179a198c30147959b9a1b7c35088a911c61c1c43c8e3d0f1f39342ff878e8efb28d410a8573084a1de615d8330809f16c402745d78362143410b85d686a31de447d835085430b04150431585c223ec40283148ef30b8445d434380c21092134c26906851dce17c8a28862f0c5c52d83148e6b22cc2b44551987a377448687ab07ea1a540d286850aa2165a397c7a711891c7604684f08167284c05940cb9b6e372448680cb1bb90fce1b283ff016a0fca343c6870c1a1a52388c6850d291be61ff830e8cf720bc485464593ae23b2317c3eb0a3a))) (q (ReplayFast.packedGroup 6 0x28d449484010c9614240f941a9813e1b943ed861f0f42263c01a8a3512522504284890e830728cc0c1825b08be263c01a8941013e201c2308457146a24a41708a33039206a45058a110f960b4c4c7892905c2027c403825b1466072401a84ab094e11d4200831706420d941f842d38f621504564840105aa0c5c0f9856f067e0b4a2a8ca13064911d64a0846108ae1d6c23a857b0e92275403d85bd01ee07820d4c98f006a2504170809f03921b943d087b10a820b842008365035111860a784608a83115c2bd860f00f617844ea88ab051e00142b9438586b60e120c1c0350306027a284c9e3117d0e662a083988307263c3f485e313c6060c51a445f817a195a04fc09f024e28cc138844584b626621f6c5870a1201721f2c25b037a09421ddc3ed146900e630f855700710c6e0d88a04861b1aa434042f98b1e117c2c841f785c216320f2c6030a9618220ecc35b11d105262d68718813f027c05a831b1469027e51981b1140a27444c7803513e6027c5198149146a2704055860b1ab2332c61e8301015a0eec5118bb913fa248c4da8c990d7a266c3618c8b19260dac66b899d1106183436386f90bf6111466983991ac225bc47f86cd125236ac6dc86d91bd20b843318bcd0a9639fc72a81d908020c5c17c8ca083b325046d58663179a313c307879f19420dbc1c68d8d03ed05264c78035013e28cc4f9879113ae02ac4e28a09141a281c51a840b05c207cc3a88753037e178c12d87750ee205241b3836311262784128861b03b20b5408e84ab03c90be6627869b066e35bc17c83d90d0e07de5148db51b9e1a646f08ddd11c60f920f9c65f0b1e1984351855f05b50796253881482930e3c1f884011099027e04f83f31469027e1b28d59189e332c71a80350c1630f418080ad14460eec4c78e55177227f449189b519321af44cd86c3013e0d9401a898f146607245028149137207ca0a4c5e313ae0d944f989c7015628d420582e111d20e3c18683f10c36247445288a109e224bc0fb8926813f322c0de8c9306d6335c4ce8883146628142a58bcd0df2198c2fd844519a60e646b0896f1afa23fc36286cd146a102c170860d0292269c6f488e9071e0fc46d580c1017e10042b689410c1e36e403f879f0db2389465088a906de0e343838d8d1452027a0a4c1bd140a096c1b28035131e102c17088e9071e0fc430d80bf080227444a0860f08ea197413b82510dd215442ab84e70d5a01ec0f2858303c208540a4409f9b6a373c34c8de11bba238c28588791c5238f471c8e4d1c9217fc2fa809e8293052442f46ad86ca102c17088e903520e3c186891d0c36229427841f783ee163a0c1c36508160b84474838f07e2186c20086330c6e060c35644fb90f238a471e8e391c9a39242ff84fa8f4312ac4a6467193d220a2313c1c914090c3644e8a35123a0b841f842d3907220bc33841f3931e00d44a089e30bc628d420581f308020fe448e860f0f42229444e88a11146197449384f10d5217220f9c5e303e6189c168830d05a5189e3d48866861b1aa431342d385a2172414585ad0f52277c16984ab061a28d23d4c2ed07e11e86433822505da15dc20083f08f1f173438c477d88161ea23bcc92313691d866c78a288eb30b843e6456b86ca0d4215fc2bf0ad5181630283b28e870bac3e847178b1e172431c434385920d0a314c5ab0cb113ee29985f509ae18a41eb84fb074d02e607b8906805b02e4016471394261912326c64d0b2d1be65dc8c3d179a198c11e45a58eb216f22a8c12f02661544449421f92c228ca10eccb5196e1eec10f821d0b491ae628583dd1c7a1c4c2b6878e8d3732d465b821f043a109234ac3dd1c790fce20582e107e519362e286088b0b356451a8d6f0c1a1c422a8c35d0541143e49e878a804b0094319446d9aee0dca129c27304a51116519854b197d0f166ea8dd700cf0f141e68a42806b00d4509806685f7335c4ce40e582c61d0c248406780ce28cc0728133025e0e042328089071e102c51a42e5881e02f41c0838e81cb06c412d824d08ca0c54044c0c10702143a01ac035088a02244c781430fae25b201ac089088a019c0a189d1081228cc4e28a350592102c2a8800101ca019c04482e5088a050c4e889c50aa2000451a8a33081206fc232803481cb04cc09784de806b102c176846d062a00d40728a0f05f515463b08a35098e263c266892514050c761e7831c84d30ff413444458112263c372896d088a15442058a348aa3091c1768500888b263c03382e501121b944b682ed0a5a11141b28717037a28cc18a8a3505f70bb4164825b05f51116033844514690bee20584df00c20bea01cc0390df111161b2840b0886111439d838e85f700d4189809308490b96044898f0aae1b92044c98f011200e42c2855105ca1ba44b642e58b0a022401c82fb146601d4172460580c2015e02b888e8b0b02244c785850956263c30286e912e518160de88f7011116160a18557037e1ba447b430f98da26d2186c30d061d155e25589728a1f02fc39d82eb0e2d13a609783c089bf0e044fa446d8a760c5426f43d5866e0aaa009c47b00250c5607488408113019c51a840b131e119423680890dd204cc097896d05da137c5194089811213a4033846d08e6119451a860d1ab2332c61e8301015a0eec5118bb913fa248c4da8c990d7a) (q (ReplayFast.packedGroup 6 0x290c24d8780827706c409d80ed0d4d125e18786490ef1029e15180a6882b08e43e0434f8e0e10521a4cddf0a15069e1098215034e0d241a7828c84c309ac1308632892716346e68de10dae238c2108db51b92377435c447b851211ec09f88cc89171abc10243bb88160e961648060847327f43598c59061e08e21b0c9171c690b4e65082d2865717a418c4267946a0cac55383308063099c01843378e7607144bd42f184e607143c441f9893a1f820a0c4970fc1019600b801900360d82019c2f3142600cc0a0806503f210d421b86cd0c8907e601984c1092a1f320edc9d1137d01962058337037e28cc260827100ca14fc0fc406585e2122c1d28a13028227144ea8a3304e2102c19b81bf006610dc21a84c1022a07e429285390e76019437b825f04ae076c402807105b2011c31e43a585e200cc1b4840b086e10d439d83e6866f050450985a9081628cc29f8271098206c40fc42f18066130424a87cc83f303fc08a87ba82e7201c3b64141806610cc2608141092a12320b3c1730411048e2c2869681431044295863080eb0b2c1e140338c32284c3f581f902ce274401980a1137e27140df8a330a7e0bc41f4827101fe01d415d85b7067a0e74091407582ce274450980a1137e06fc51987eb03f22714178827101fe102c01984c100ea1fac30c83e9000a0cdc091439d905e2852091c1230b461e4c189854f0739048e30c87eb0ab6048c051439d893e202a091c5471306048a178c3bb146502863f5861906d21d641f4840b12fe0bc203aca33014201d2178c2f110150ce626689be80eb15cc146808700e90cd61b18766822b0cdc08a430592fe048a0b3c167060a27444bf87eb07d2102c1b282f101750c16312850085e318643f5854f07e107e64c2830482cb0bc447841238d1e24e42de411585760cca05dc749120e04e426e40a38fd60e92019c2f3006501ce249877e80cb28cc13881b101fe13043cf80730b6e0a3419d83390a7214944658064806700cc05d84370816028c0a0873b07ce12cc1c0830b119901ce260879f05b215cc146804703c601cc31e40e18ae6078a05dca1308161e4415889d110b602ec1dd8a3281771fac30c83e9142a24e449987490b1e17844a3854f0ab6238446f81cf01760da41f840bb8b1613d43fe81cd125219aa050c017066901d621784bf037e1dda020c74d13ae26fa019c4c100662a6c3e640338f221fc43af81bf142628cc20582b110c2274449c89371266028451982b10f22218449d8a130ce627443f881bf00ea154c25f8033008203dc3d0404181c20102019ca33006601d44e8840b09820ac43d080f7073a1d2a050c7eb0c3209c42c783e901fe156c3a485a30b3a073c14b85e1128e153c26688210af2238446f80010b16127c27a89010ffa073407b874f0e7618ba020c40b0082011c1c082890ae202ec27d80a114fa04540b28087024507d60fa81f903cd1fc63c88a130816130421783690f9a0c241f847dd8fd624423e6c14109191ea605188f08f4325fc480467390d221ea294c2cb0ce50cd6146842500820cd2085c57302150e7605083c287370e741cd83c281fb14a407e410b946614bc08540f381e60a32095c49d025513ee01087a0882b370406586a10a16105427d45718ae21ea23ddc79f0b6d1ea62db87a1819e16d23cfc0410f2b0cf416c479186ca28cc3c882f30c321fac1f4845f12fe102c40583f1080a251a3c8c2f302cd00ce02380328ceb086433a455386d21f321f7ccbf0ac503366bd86c50a2635841f78d770f5603342a947758e92240a3b8cd910bf500e600380388e63125c12d87308ecf0bbc150473181ea0562366c73b04b11186230828e88db04bc1c043d7946a35bc306846c85870bbc16141ef9ac207ba1d3c3d7074d1b1e298835d09f1072e0e583c0873332841cc46c3825a1182360cddd08291ab613884448293201c0a44527826a149a34dc8c71af5159639f872087c72f8c2b28be0878f0f1c1f1436d8a620db22bbc5db0aed1a2e3988733148905f60be86288d0f36442c64683824e2042340c5970f290d2e6e78de0834f21541a581a68ccf057409488768497092c6314315825e0c52307ce451276391a304cc6305063192280c40b0a010dc6348866685870dc4161411d823a046450143db8d820f6a301c99b07b5135e36086c287af135c1eb43c789ae0f1a2fdc8ff0d99165e47f8dba8b1b23fc6dc40ad815a288a2b1ccd91339157e63789b48a8314fc519407f836e01fa242ca13090914264a48a3288eb253c341431583660c520c8c4ab0321117e0db89ea87db057434543bb83621fda190c1bf0ecd060e3fa818284d312a413442d78956253211cc2391465032e06582d684df09bc519402d826600b205cc3c1017221020f2c1e50b2d044e4c785b114ba044a182c8e111310b56093897485a7211c2cb42218fda1f9427b418391c2158a04fc305044100e604f898f0dca060c50980388307027c01a818313e6284c2c542c5997e105a11ccca104dd069e0d3857283e7237c41441a9899a0c920c1c09f0c3228cc04f8035030606a42b58a35100e04cc0978463048e08e41c7841b0aea1e140e486e5131e0b8449482c503e612ac25387a10f9611d20f9c7b1039225042a0828f000a0fb20d4c183026604bc231809f048e06a401a809f131e20f45058a110776) (ReplayFast.packedGroup 6 0x2c6255897f0e8900a612282410dca263c014846b08ce030405f843f0d4a284c3c1896d0ce612ac1768a3707f228d40d58a330b66082c102805f0ae610941554029942602f431288070d8602fc060898f12821b940c08119017a060431288070d8602fc4c782950d521cec01482db146a02c43a4840b0f0a0fc447282210a9d046621c81190be6124c3e3859b088e0cac23883948927047c08c8625090910e605e81810872189440386c3017e03044c78941048a08ec2528a35131e201c36186e5088e25b431182ed12821f1c27689f3135202ac147854f092512964f98a330b460be4147858f0b5a1e142cd84a5051623943e389c5000220ec4ea89cd0e7624bc493806f09ee1c3c31844718cc2239432a43958fca0884238432b90720a3c2c78395065518c633a81e68c470c9451b840b03b1124e20583f0887310e43a644718c4625ca083cd61020d10ee40386c28873284c41e4395915a229c32a418193f220244c68180820f0f5c6da40af842611c2040c0bf015e090408380c101010abe1378ca0810328d41708a13116602041fc8673146d02060408a3481ff263c4a0408188160fc41c0839f07420202057c0bf020e02bc21c843b0e7502be0838e7f018218f40578e351ab20abc3a68c8b016a2ee44fe86b3015a325c05e8bcd0cc6011424b822f194228cc4438563110637a435d854b0d7e0f6c72a80ff0fae1f3c3ed8dc1048e08ec51a8d6f125218346bd8a371b561b246c885130f0612ac31886bb194228cc2a586bf016a2ee44fe86b3015a325c05e822f0ac60f6c6b78a350c1a1b2428988831af636446e080ff055e1f6c0838241072a124c1eb8d61082e17f44bf86f88c63043c2fe84171ac20f5c249849101321d2c1cbc0f500990e5651a840b1baa1eac21480a5072a0e5c310c0810e7503fe1208245020e0abc3eb8a3301fe084c3a086af00ee263c0a484cd00021cea157c6e5016a02f45e680c1020e02fc45980af1c6a18f412382450482189411d82af0c621be43338bb90cc637a45098d59094e1a9c07a804d02a600ec3108929146918866d586db0fd221742f185d511c2151c4bc86208db712444fe86b3015a011424b8c99192a0dac650826f0ac6220c00586bd07b628cc73f8e551b82322c2a585fd082e35844b78d7d0d8a144c1eb84928d4f28dc4948a348ccf041c05f80c11166284c2d48a37125228d22b3c40b0acd18c65098666885328d4170863087c3102c00882790a820ef42d48a36832b15040ca42af9426199c01080191426263c51982af0ae602143a040a98db61f72014c0a900520a2218bc6e5131e25b2083c10705c228d2188c4950fbd0abe255849512e5041e0838a3484cb1754132427b80761c040a94107820e24a451b4203892a001c2464107946602fc060813b020d05ee0bd855a82770d9403f411d88160fc2083c245048e02d44e8813b048218941f088070dca129c07a82950ff61f9c3578a3508161bf407a87e7055e0ac43fd86af052a201c37284a701ea284c4c78a33023a1c841e0882106721514113892b04f6080c2c784290d5e1a9c07d86e5100e187c38c85b10b5628d414782970816178421289d90662101418b8311016e041a37ec98f023a1c6441085b1031e28cc07385210a821ec42db43e18fe228d209dc4a701ea284c123862504761eec05a80bf0182091c1228625047628d451987c70fae1f3c07a8a130f7e0e043fd813b0d5e263c4bb811d0e42064426686fd0ab6056c32d828306d20f823dfc40b094e1e4c1f882890ff604ec357898f12ee25b43908989000e1bf43df47bb946a1fc414a817302a600ec41a88210f751fc606083810f261cea3f3c6a714651efe18581528f7727444df40e781ce1f9a3d4c5e310991e7e07688408f3b10bc51b435d91660a241ae8793854e0a821c3c0bd070d1e462058a3489cb265427244538b561cac22940a184ea12f405047898daa1e0e4c7897283b721bc0ed477785e614023b6c2890c7a1fea3b3c36512951d5e349897f0ead0d6e4ea89d10f7e0d6c51b474f84ee082a15ec2bd05191d2e4c7837a8c7716dc042850889bf14ec26f45d5807618ea206c40d059d166e252859a863317542f38318802f28cc00f8017036216e237bc2c90d1d1b5e2dd84fb88020fc21e8c54b1465017627d805c82e32a3c0b8423987a208e220ac3d1082917a63a685e8822b045451a46678c3205ca095c2e30255155e0af8666888712742ab4075883601d2161c44305851b360e481168037006c00b81a4803b008400e81a48d1f14ec1d541b5946606d410645df8daa177a2e9c3bd04f101261998049078515f63a4828f1072218a01bc0370d1d0cae2e9832a854b0ac4152857d146d1ae6351858e847f0894113885b1346218a040c081134905c6119823f02e11a3e19e876286870d0c51a4671939a264a1a1c34305920cca0b2c7a902c918c621286308c8b28cc13888728c6328d41988a5d06650ade4bf80ba85470a8c15b462f946a005c00c833d0af200ac19646238ce224ba127c26b0fd6093a2f4ca131079169e31e87828b47057c0a7898f12bd017612d81ab00b9162e2d686230b4d15fe3a689d31385050621582f30281104e17984128ae31e74197420d841a28ca29fca13104514ae344846889f706c412d858689bb28d420d857f14ba0cc224dc135022e))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc35187411466164429c8005041a0124256832480ab01f42d885ad04ce133427e84850ece0ea415c808d09e213bc264858f0b82161c31d860500a9073e4038575078601242d884b7033e023443e86af0d521a8c10680050b9505ce0bb820480fb201c3c784b680af015c02ac05502a901b6204820b1469005e05e8a130dca201c0148247048a0904312823b146a102c1708017131e1e0c100897d12f201b450986e5002e356405a8bb913fa1acc05e8bcd0cc6011424b80ad193217a4645822f0102263c10086f9055e158c441800b0d7a135c3c1897912fa139471a8a3505c200a42058e55036a201c03c82cb1b82389412382450c4a08ec03e80bd0c4a15042a3871d022101f603e84cd146632842d6854b0bfa37a40b984170dda073a03eca350816284c403876703fe139c275877b07520184519842504461bea036c2290a82151c51984f10ca602342d88209040a01f410a806d058508a60148a35125228dc4e8898f14260b8420581b5017a18944038079059608a40ff8767138e0fc443882e70b6216b4198828b05fe0a5419a873a85cf1bb45194229900e15d43af84cd015616b42e5819f06ed088e2d8833083ff284c2d4832a802f00a405f80c1048a09043128016836b01e411383c900f220dc3128241048a020401480c1017e02f4000873b036a08a41658a130dca28d4179840b09ca201c3f187ed0fca07fc2d883c314661d5411186610b1e0b9c399837c844713c4046822283ff194c2c886610d4607fc17343c994260c5a194c6a3146a0f0c194837d0e66151a1cac40b04471adc1d48a3706ca10ba0ffc98b0e661c920dac2230452089c00088070aea0b2c3ed87d71466005c41b8317146a102c17981b50b621bec329859105320f2c024835b146e274425f854507560f2404741b5946a0bcc2058a330aea099c1e189ff072a13c404681ff052e063c19e842501f606d21e5c4c1072907fe4c7874903fe0a3a1cac98f0cb6163c3a481ff86fa1e9c0ff89a312050dde351887c86b70d4c2e94359881604521aac40b0851005e51a82e10812005a195c929146d037604280dc864b0014179840b0ae60bac51b8353068a0fc41fd885485d72744213813901ee127c1ce804c822300a41208110810b0254042874085cf13d452289c9138d0a8e2e6892a847f25fc25741ab83561352100c97f09c1073e6b0896f1afa1b142fd8e7f142615b41eb868083830ac4189417389da0da44e289bd0ce21f3c32940b3890212ac3c14079931e01e401482410c4a02f40598173017e030403c8029048a09043128467040228d20b9c14f124e24ac2a089370b1e13c40468a350223004431040b3817e03045098079005209141208625016610fc233831705da005c51a40b3946602f412082450d5e1d041098079020e18944038575017e030405985b1146a102c170811100de0a2405284250661044605e8625048209140408079100e02d451a8a330d5e1d041098a13020e1a8c4c786e5048e08ec0b981c10cb613c42e681110a8213ac43181cf142625fc3f58789101a175424084050af1073e15587c7137a0aa411581ce82e718944038575016616b451986a309ca263c3728a13051e1d2400288630ae615044f285cd09e2197c330882912e625dc240804d02e608fc27e41cf91de25da059ca33033e193c3a485cd0a82218a03cc029048e09141208625131e0a8c0a78a33018202fc05e80790d5e108c354880705120e0400082e70222162c3c88a35099a0a2c1f883350582173c175827880f302d403c80bd0c4a201c2ba80810546263c0a78a130dca00a41238245048208ec493892b02921c8438c8541126e1d2451a85b10b1e0a5c0e0840b05c213c404685e7040a004439d829500da0a2c1618a130c4a02cc3f58173044a14d44d181ce85d70ddc51b41118d5215d42e6854110c624dc3a485910bce0442161c18f08861582155c5d50886054a151ca350812082a110c2ed05c625b2105c029048a090431280c1017e0806170801683eb0c1c04940178816201c51980170b6607d437d85b1084a11f20fac581107d053e49c86a31255046620b80a680f303041228079070207d203cca35048a00a4170814f0816091c11d83f107ee0ff451981f50e76046419a82c106120c2c13c815508920f2c030853900f107d60bd8a328353150429889c2829f28d44bf812b09c2263a08cc0bf01821cec17583810545041e3a082151465025e3ad880a812b025404b8158805300a44948a34814f35bc4638d7b0d8a200c289858d1b9a1b7c45487071bc2238c43c8e3d1c9a17fc29983c703e217d47248e391c52142c6ee81071b9100a6014814f146e189405a80bd02321542014c0bd146e00a422b8625016a029c51b89d1146e22fc43440a7851e029c3e787d50649029e51b85e1146a102c17089d103ea28dc436866b105a284c19281a90f8e029a0fac3f1123a21a20efc42301d207d20b4c97709561f7a085c41b03b1029e2c782f902d2156a014ca33146a02f406080ff010200a412382450482189418a873b014e042c5098673146d042e1ac8504814f000418a8a1305c20d6c23183550586029c51b82b110d208042a284ab12fe25f419287cf0fae13340ef87450215077e2d681df0f0e197c43f418187f20f5402e417b820a1d9208cc65d025a1f3c3e3817b05f1) (ReplayFast.packedGroup 6 0x21401082b900ae18ea028c0570519007e5198001004e263c12280170482017c17082cb09ba007c028817902ee01d202fc05f058205ec39d405f85c2137400f833d00a214f43578541124d016608785fc80a71b944c789910e4216c424582d9010e1092010ca33010e017c10440018c4a0204010898f000202d44948a37009e0b840608a33048e091411d824100a6132c25a816d02f2284c372815b0e82110c0378211042e075c1c088fb0cde101a029c0bd100e356405a8bb913fa1acc0568663179a011424b8c99045e32843128081004e263c0008029125228dc02786f904de158c441800b0d7a135c6d58de9146615b471a8e251b82091c122823b0482014c72a8a130dca17a42218c8b010a35bc2a585fd082e03340538e7f00b202644d987a680b337a40138e35005224a46d58d59010215b40298a130dca370405a8bb913fa1acc05680bd0cc62f340228497193208bc6508625131e000451b804f0df209bc2b18e251caa002c35e84d7146617a42a58c8b0bfa105c053878312f2201c4e8853f03521fb43f28111011a05f40d7846f13da1e9a029c4830041013e4e8820100660e74368880706f60efc051859d099a14ac2e1828a800300046508a330042263c04080270ada38d471280291b82091c122823b0482284c2418e55040230f418080ad001635644948a371b5621bc25f804f189e0c5c3728c59044e0b5c6f4814f010a02d405e811101321be406885e90abe322c4438c99045e152c2fe85630d7a135c08c404f804e00a451b8a13010228cc25f8021131e120c1008039002e106c12382450476090402784ed00a602dc22482b302b60ad4037844f0895013e52e8a13146612fc4c78201002e106c1238245047609040a187d705ae08844b9818f016218ea010c021014a013c39d40539466021c27584ed02cd0146519833d0ae61d02027c051009e01bc03b802105760b2c0138081002e091c122823b048218943a08481131e053c4948a330ae628dc171841b00060bac026833d051e18bc196840113b60ac44a385530385014603780771426008415d8247048a08ec12086e5131e28cc3a080b3047e27da027c9d1125228da012c139125228da010c02509d6150400b841b005228cc5338061004a28cc533852509d61504122823b04820e44029804f004201644e9874d0551013e0108019017a03045198081002e106c122823b0482284c2bf8573041a02bc170808307e20f0c0f3804f01f201441af4053942600942a084eb010215fc0148391017a03045198a670a4a009c00b841b048e091411d824100a628cc1ad82e10091014e51b82e107860fc4024833301a60a34106889b00ee03e41af851b00a61144027844d02c200cc04f406187620da41a987c90a41014628c805080b328cc00c821301260832012c0bd142600943e3805906d20d941a9879c80b3009417087c3002e106c0148625075201841d9808d00b200a400b802505c21fa4122823b0482106c1d9804901a9016651b89d1146e01241e183330b62034c32c828d0cba18b414c831d0d961b5a012c165004a0b8400b841b048e091411d8241095625fc02481150c75009606080170836091412082e1004a101402c40258c4a020405a82e10482005c20d82cf048e091411d816907d21974012864b0c6a01ec2ed803b0b3203c4090848481e3106c40a80f703c207a40a98a3301e2069c1994169816a18943ad808113a204e4170801708360914120828f0532012408a85b682cb24a451b40d594660ee41de85090ae6024e04181e706fe07a202cc3f1070201dc519875d0e82084c2128332804f284c0498027048e016406a82e1131e1b940b440d580b212e401382c9002e106c122824105da0124199873b146616e429d810901aa11e202cc31705da009c1648247048a016423984230e75016600b841b048a090408a80490b71009e01482c9002e106c122824108ca119c02c8027062e0bb408a80490b71024e00b841b05de00a41b183f1018202fc16482470476024c0b2846508ce1b944c780b304020ccc0fa8342812700a41238335002e106c177836307e20b2411d898f0812018405b841b06120bfc18587df040219dc049828d008611f20efc6c51ade35ea0e8c9fd0bb1073e10f87c0816f02dc06783b2836b3164187419f894207420cac80109b5007e51a801f00420d520b9c2e3062101f6348821b0f721ed4414890680f31cac2e3406d995a330a035c801101e291202fc05f00d60eba013ca35088223d417b802706f101566318c650e721cfc5224017802e06d405e880700f20b2c0148247048a0904312823b0dca28d4205806d131e01542a08921122628cc03e8a3314261b9451a82e10816201c16585b10b5a0f0c26684fd090a11fc04287ed02e602341ca8369075105ce51a840b0596099c27884ef09920ca42c785c1067a159a03ec7190df605cc4ff405580da263c50986e5146a0b84014840b017a17a400b81b5100e01e41658247048a0904312823b039e130423f848314661e9c02a8a13146a0b84014840b0bd2005c0da80790596091c122823b00fa16c42d682670786133427e847f14661d9c0ca81a90a62299c1d889d103be226c51b873b0b0e015c1f0407d80da263c0408a3505c2102c05e80170c4a201c2ba80790596091c1228241047612dc0cf808d10fa)) (q (ReplayFast.packedGroup 6 0x28dc03b86d508a501de147813d128e00ec33285b10a9201dc2e44169886a10dc39d80c700e220cc279403384e200cc2794167886a10dc39d82f30965038622d84590c220382063c2f3086a10dc39d84b303620bcc21a84370e76102c1f3816704e2031c13b840500f6058c1798435086e1cec12c876904b6263c2158a37049a18643688947077e284c0b280a882cf031c179840b086a10dc39d83e7080a01ec39d824f091200ec17983670ed20e0423d824904aa199440385b1131e074c0cf41658486268c500822d0cd9058e1a9840b11d1058617984c10f99055640386d1077d00be0a3802e829307241ab413184a2066427940cb81960c3c2af894503a1048614787490cf5046e50f81a50b8904665e686630bed04560cb85c480c328d415d80608227049c3564111946a0b841ac410f8dc60522086c00104a9041e315872681f303441174021883a0082051ca4310aa150a04fc00b01a21af411780a2808b027c02240f19b26163206fcd930b2d03766c985fa81b7231c0ef40d9918e35f206ac88303bd034e4418d7c815b02b464b40d1815a3262005c0ad0015033e11e85fc819b08f464a40cb93fa17e205bc9fd0d6502ce15e8a34809f224c02740b184720e62057c0f704f5029e0d9879e814b0b7c3c940a385f6180a050c2e90b11027e0b586b280db28cc650854b00d9025e056800b19321af2042c1630342068c1e2406f80de0da451a840b00020e3a037c08500de0a544348369146a102c3bb82f3017e030439d83f1088e0b0451982f30816072405082790d8e036406f80f90935021603789b1137626dc434887110de0da4042852d052a046c44882ed146a102c1648651037a14041f880d9017e03041fe801314660bfc199847d09621314239811310aa1d3a042c2d10d52115444a898f11e624b2037c06f146501fe248869c80df208414883690a6207240378135146a1ddc17980bf088e13e424e8781014501be03781270d5901be410886910e226dc0428369146a102c437861f07e210140ec8dab071e02fc2e4806f0c4e1be45e6816b0ef214c41488c3d1bd201fc1dd8651012e0d7409781ca812f38946278869146a102c0ec8dab0c1a35bc665806f187a0c040568627179a05ac3bc8c990df232541b582fb1ab2220c6bd8d910b1a002c35e83db004e144c6e08dcd0dbe0da44db887110de0b4430f83f1080a198c5dc8e55136237a43c1889102de2324650824b03ca105406d85850d42032c34b88e30a1610841ee897d0ada25e471487091c7e39342ff8533078e07c42fa8e490d3e1a746eb85af110a235c31c810d013d01fe6278ccb060202b464c8c9506d60bec00586bd07b602fc2e48663177239543138bcd052238d4448816f1192328413787c100fe28d43068d6f1ab2220c6bd8d910b1a009c2898dc11b9a1b7c3b986a111c61084712856d069e029c2c287ab012d028e366826909fe111413a8406813f1ef43c5409784960792049c1e50b0902161f98a3480df28d41b48093146628d41b4808501861d6420582e107e2101404b8821052202fc03f809f0dfe1c14037409f812e208414883691466021405f875908160b841f8840500fe025c4108a330392096c34185ad10e221bc367859d15ea0e744c785ef0e2e22243d0409793761a24234409380020216205838e810704c43b64081836e15a203bca3713a220b40e140758a6e0b3a037c3e9012d018651a83410665017e3b08d6f0d09017651b88690c21015e12d859480a724cc14e405185d21232027c1c507820a22024c7d30c71010e32f87ef0f5100ae10c8a32805337544698dd6804f35bc51a860d0d91008614082ce803f28d42058374802f313c32481b4800300044c786e50102007c40380b50c4a25fc3a58929146e27441ce80a3009e1c0c1c540018002091451982e10bd2284c4c786e5003e201c06080b5002e106c123823b0c4a00841b4836507020d4c21180e9146e1abc0a187190f8e16c432182ab00f607a410a82c2804328cc2a580b5177227f435980ad001602f45e68663008a125c64c86bd003e043c64a836b00520914157856307b617a46458027131e020400b841b048e08ec1208ca10bfa105c024814f0056150402186e514260b5c170898f100e15b471a8e2507e237a404280211b8235640d583fd07ee28dc6d58099014e395400384bd095a02dc1858855051a05543a081ad145d010e00b802b050e15040148001048a28cc0408027131e01240a786e5016a2ee44fe86b3017a2f343318045092e007c0878a13055e152c2f48c8b0476091c40382e1194217f420b80ad0016326435e8c9506d6158c1ed856d1c6a389420d8dc10482010c3728a13131e110a021c48d010a39543c18d59035625f40298dab1bd21cdc053402b8dca284c4c78443146609141208029002e08ec123802700020b84024898f124e1abc3a0841b08461cec16082790542033c2b98213020e015c198802b00860552024c029002e08ec1238027100e007c3728a33048a284c170898f08360904165827900a228cc00b841b00520b2c13c823b048e02043728001048a284c17085e904821abc48c8741020e108c39d82a10562033c2b9804905ae037426181d713a2017451b40518e3216c403a833105ae017c2d585410596106c38c872f0b620a5c03a833105ae034c042805080bf) (q (ReplayFast.packedGroup 6 0x5f20cfc36910d221420cec9cb0a0505f65dc8bcd02f9066618d81188277140405f813a830306c428a818082332ee408c411b979a0142015cc8b0f560fd4015811a8317129c0c5404f817e0304027409181220a3a0cac0eb18c9037e6458797029237546eb87ab1b9223741258db500e6037a081ca330a76022c20781030d1e268415f8544831f150429885a8831706e40dd82c70f8a0a220bfc60f1c91013e163804e82fb198c1c640519466152c6508c8b1772014450f41619c5605820bdc97f0daa25ca0bccd59071905de2b6815882e7096c191417185d20e1200bc0b7002d01d6208807482db27bc3de416b813a0e9a090c69312fe04820b4ce550bfd059e7268606808b065c0224165813a0f1a0abce2902ad058e1ee870882c30f7471f415990f21c220abc8791c7d05566e686dc829337346f1400b80161af20a3ce7f0e29050673f86b0813b39fc04e400d801a1d0a09ec42b02e5008629c8020814f10c405340cd81960332022c045061d04c64c786e512e5040628986d881e700043bb40f193c604e43a485a481db0b2426f40eb8b5e00a43458736808328d4020835308160b841fc83f08083284c51a8a370082102c000838e81c30d941b4814280830d941b4804081bf358c1eb402b996e00ac65a40d79ab200c2029c98712f2014a02fc05f1b6901c665080711465034e17080010a01031e1b980de8063358401840718a9a01c2062c59f0c6d00c606c80308047171401140a98002332a051c243033a0a3a03bc5a900de271a039ca331942152c32640719952152c4e740679b823722031cd6101a501766b1860080a3198c067404d893a0142025c52d074900ce3068a34802f032c00b8c3c806303c46b78d76805f096c1cb4023858a1eba002c2f30816008c000851d004600041798a3704b2001409a849501ea167c01781b108be096c12a81530c3200ec019836306ce27440258031018a020c0f6861c8097012c011800105e6001424a81b1026a096c12a803306ce0d8c0f687c50105012e30e807b0c661f2c3e389be8067000420583e6805f0bcc011800108160f9c0118001146e0bcc12c83650e25008e09a802304b60932011c005026a06c426c8117028200cc24a840b05e6030406180bf0c7a263c2478023038e0d4c0a486b50106039c07586af00960174357823303f607f402684d5077a00ba02ec25104c601742928345148501764a184d513e60b6c49388af116a22e44cb87bd09e228242b7404b81d614540b8832e804700142938135017e030424a82f30c7a123451b80070562123c2d3898f018606c408b81410066102c15382ad0e76020c07380eb0d5e008c4ea89d702e215c2011c023080a2b2446f88e1006e0fc4146836906ca0a5c2a283cf00960cbc07582b1026a09dc11980d702b200ec181863f00ba1d4c03182830e7e133a031c0630e4216c4168896b0a52099a031c71b12c61c8a02ec9c10f5a159427a404b8bae096c054882500c6062a011c0bf000a03040d88135092a0bcc31e848d146e001c15380830d5e1cec07580e7052a0ac424785a7131e045c019840b0046012c2f1867f00ba16fc1b4886f10420fc416885ad07fa0c2c47d871f00ce055c29281ad0b69012e09a81170bae0cbc12d80a903da101c30e8369070500be4f9817f0769008e51b88710aed001603880a9000a008c0d88076804706c40178495004601c40b18a3705e612340038073055a0a9c32d85e1052e0ac424780050066102c063840500b60fc4061873b06d2039c0768425051a15e42ea804b04d61fcc09880a302e20a6c4ea88dd0a89031e51b82b1128e030c12c89d1038502a612f8511093101de136825704a101ce038800501521254011807102c628dc17981610fbe263c002840b018201cc20288df11c20fc41b18381038a1b5427186af032a01dc229872f0aba1c82039c495004605840178005017e030c060807102c628dc179848d000e263c039802305820d8c2f240738512071414a807309c603b43578077094216b4410832f046605c40f689d507061872054c25b049901de13b832e80e728dc039861080e3008c0a2876900e21cec16085e480e31da420582f307cd00ce29c8275097a1032017c00505e602d420583e70ed20974126400585e6000425983ff05e6000420580050ed20f9a002c0710c32058c51b8405019212540118161100e0bcc0008259028e00bc4c7848d0fbe055450985f10152001c00281bf02ca15cc03d861d061608d4019866480e318640b18a37080a032424a802302c2201c179800104b2263c24687df091e055450985f1015212f400381bf02ca01ec1fb83fd054e01c442a82890c3a03b4475850d03c500ce2d8819e804710d421b873b018e01c40b18a371066059c0198023131e10140708163086a10dc39d80c700e218f4179843304b200bc01180770362001412d818a81c305541ff80c98c32251a03bc713146d008e21a80c700e220cc1798163146e10dc39d863d02ce00cc4c7840504b2102c0b48277019201dc3098163146e059c21a84370e76031c0388833049a101417984950c7a00bc019898f020205a413b826d04ea2a3c2058259019201dc00280e101e60c1c01182f3027903ce2b98665062616c440284a10a4a1434357875d01e6078a09ec48305b1032636a837a80ef0934064826b131e) (ReplayFast.packedGroup 6 0xbc2071c08106a2028c200811d1469028e0e98a3713ae263c2f1857b01de090c38b82d10516163c2d6859902de18dc14780a312e21fd43f7880f12f218aa040ca33146e002c4eb898f068e134c30a8753141a28242e789c1011a15044f280810d461e6449c89790f16061446f816d0c8e28d41d586f70596053a040c00b146e275c3a989c113ca150430a85cf011a0c642698dc1068e2824506811f19962ee461e80cb016e027c07c82fb1ab203540e9856d1c4a37a46508a330cc636ac01980810dd2254c09c80f10c1216ac0718363018a014c5e681b90062080c45481251b9207ac02e87af03ca35b46278127025e07d2071c00b0ea628dc4eb89c10a8228cc0718a34830b1a2c03e837082db28dc2f1857b0c6e234c3f78828825f071432241259c4a05244718159028e0f1c04e82131442055c1b088451212222c6eb4081801628dc4eb8753138227942a086150b9e023418c84d3068e28341498a33187a198c4c785e3199604941b18aaf112603140dc812f0b5603c43a4828f010228d42558427048620bc10c863f05c202bc02d85450dee08cc11b8231054504be7128de90016134c6e08dab19962ee406580b7013e03e417d8d5901aa00c410188a9179a18543a98319006628dc4eb89c113ca15042e7808d068e2824506811f03a615b46508a330cc6263c51a82e100a6237c02d805501821cec0e28645189e079402e81eb1b9205244718159028e0f1c04e82131442055c48f88450e6e1c7a092c00b0ea628dc4eb89c10a8228cc0718a3480a728dc2f1857b0486163c14787170c6e06143ec826b0fde014c1268a45018209f40e289050ca503162f18273140a02f432082f10f6e145c06240e3946e18543a985cf011a134c4eb85e3023a102c202891d071e1df402180e2810328dc2f180f103e6020205cc65d0c51020651b89e3051e03c44178829119e16ea005c00b146501a62f78ac506f5002e01c800b0c4e02e451b8365131e178c03789d713e628d4170840b07e2101448e8243113a229445084f10d72249a005c365007228dc005812f131e14c40058365017200e409284010bbe01a45138080825f089c3f9898f060a278c2ef8757056e0bb42c7867d07e2102c51a411d85c20472092ca3713ae01bc3f9898f0bc61dfc40682430e16163c3c482cd0d4628344d78125125900e630d8365071e102c51a400b801614c40e48a3505c20d9428080bf094e1f1439a400b8226332c05c8a3700de189c71285e31ab228d420582e10c1a313c61e8bb9016e032c0688663179a033400582fb07b603542b6836513ae370471a8dab1bd20fc42028611048600e465081b90062080c45487071ade04443d783d903d607946e4858502921a5c47180fd944205a2071ca370bc603bc4eb824303a6263c3a985d10bba02341d683a911b6234c165814f0e2e163c14781870c6e061402987f5045213d450689c68173038c0b68a35146e102c170836513ae01bc0e485e30a020fc405f80c1080a24743528013008622f4460812f045220a449980b881c7038c30d8365071e102c51a40e3946e275c1b280e30fe6089c51a82c905c2102c1b6850107e203042a786a5056e141c45b40e3946a0b8420583650a5e1944164836d01fa28dc4eb806f0392178c28083f10182101448e86a50c22004c1e68035021204bc07181a3022e1ecc47d84a30f6108be1068e4881fb131407e41cf9772073c0f240fd84ea03f2116c05d00be37220bfca3509620cec199416986921e940b4817f043d08a64e98a4510521fd416642278fe60fa2105c7a51c92082a111c60907a5082e3868169044508261048e4904160e9a111c20b04120e9a10cc219146d087e104820b078d086e05881ea841f083c51b401f803e11f417f8034843320bc46b8544816302c41698d6306dd01e62d0807880eb131413a80748283393c0a041699c9e05a210bce4f0c0d08567268140842739340b442119c5638e2106ce290d3d03666b180d88417395414241479caa051a104ce550d5505563b8815481bb03740aa42038a2605520ffc7710db1045606e86d8819b03341b540598a9a0daa007c11500b10036007800c82db239c0b641f992fa0b32072c0e509460f12077ca3713c603ba009c289054a004a048c091146d079e21e81e6809b04d402641f5824e0cda0f4c2e1093a05cc21f87e080f316ac03c418b894e062c3e281e883e316743bf41e989d203b2083c7290e5a041a022c045002d04ce02782c709d2093409981e883db0b8402782c7049a077e4498133025e02fc0ef41e98592102c26f41e785c607e2067cbb9179a198c06741e3817a1472010c4bd004107864f989d110d2148203cc65d067e01e20efc40b080507661298851026611b20dccca117722f3406681b883af033465441d38dc20c320e7c113189d01263308048839702fc22341c789ee0b6a0ddc0c10a0106e665481ce807b00f451b41b584b606d20dbc0a905a906d600089e68367150443241ad858a0f42092c58f127e04920d5c2a7086a080a092c50f0b1d029e09280a683470b242968478808f28d4263804705ea007a093c12705c2011c06087d08193068c06440ed88160b1c07641a9800a28ca0d3c0ad001505160198686827b17b427840a5885604f40a282f308161da41f380a50e75068e205805a83271cf40c941a1834a)))) (q (q (ReplayFast.packedGroup 6 0x714385870303be20543b184a7084a099422e80e6806728dc4eb80110c2a1d4c11383190241005623b87f30daa28dc4eb85e3091216842ce8821025e090c33f8669002a0a3c2e488d111b208942f58679020e291403581cc805b051c109816a802300d4008879b1bd2332c5dc8c3d019602dc07c82fb013e28cc00586631b560c6c0dc802d01b600cc6ac805d00be00c451a8a37080204b40ae85231b560b8401b859f07be013c080834b1c6a238c2108707028e0f1c04e82130d2a211407f80668067004401a8a33146e002c4eb898f0bc600cc4078a0d13da12ec09789c3083621bc1b48871037e1d441c782d108ea22442e4804f02de1e9c1308682806728dc5198011006a04b40ae86a3131e00cc437887108ea28d41708259009e010c024887c8067332c5dc8c3d019602dc07c82fb0cc628dc2f189d71466004418d81b90f3600b406c809f01b61a8c01a8de9131e36ac3348a350c1a1a1c01989f31142249c12d81ec806736ac6e08203001637041708611025a057429184a7146e36ac6ac87b100ba017c1ef8dc906962114360842102c6051c1e3809d04261a540c58e34805b2f346508a33187a332c0e74011806a28cc51b800b13ae263c2f18011101e28344f684bb025e270c20d886f06d221c451a8751129e22441c7811d02de013c20280ab0e2d00561218188802328dc2f181d30022185c30d85c9104203bc2008a3505c212ca008ca37001600540e9856d006a37a46658bb9187a032c05b80f905f6027c51986630bc636ac008886910420da46e083511ab206e406a8031040628d430682e1023a0964202804f00b638d43cb88e308421c1c0a383c7013a084c34a88451b9207ac6b787ae802328dc0088015941225f40c140119ab2005400581d30ada00d42538de919962ee461e80cb016e03e417d809f194228cc51b89d70cc636ac149811f10e20d1c2698753141237042e789c106323564046854113ca00cc06a8a3505c2004444980c5179a06e40188203005a237c2cf8055009e030439d8e35038a191462781e500ba07ac6e4814911c610843838147078e02741098695108a026407d8205040e08cc04a402d946e178c12182fd00a5005600581d30ada00d46f48a33187a28dc4eb8663131e332c51a860d05c2005446f84010b3e04740fb80c106c60e045e681b9038a00b441685451ade01f46e084570b56049203ecdab0f5e07ac6658bb9187a032c05b80f905f600c4519804f1c6a027c06a8a37040637240a488e308421c1c0a383c7013a084c34a884500fa3752016cdab19962ee461e80cb016e03e417d8031018228cc1b181c5009e38d45e68381013e03542b68663131e28dc14585ad024a37041018d6f0f5e07ac6e4814911c610843838147078e02741098695108a375403e8dd6802b028c078802d002a0b9203ec7ab072223741258ccb177230f406580b701f20bec018809f01aa080c519804f1c6a0d8c3d781eb1b92052403e88e3072610846ea8707108a051c34a814e80fb332c5dc8c3d019602dc04f80f905f603544fd8687040605244718421194228cc02780c10e7638d40e286450e0e313c0a381e5078e1c4404e869704260d2434a403599962ee461e80cb016e027c07c82fb001628dc01a8d5901aa21a46e083690ada38946f489d70cc636ac1a881b90062080c454807d07da22046eb879711c605640a383c7013a084c0ab88451b9228d46ac860d03d635bc3d7407d806a0da403e8401023a28d203ec00b146e074c01a88210c2e21c443789d70bc601f43fa81f880fb01f450689ed138622440b787170c661dbc213407d946e00d40058a350c1a38946f488691b8236ac6658bb9187a032c05b809f01f20bec0e988211ab20354331836906a206e40188203115215b42f1805b0f2e238c0ac8147078e02741098157108a37240f58d6f0f5d016e2d68617035e1cdc32e87d90b32171a024c6e70c2e263c4d589e5112225cc414816f009100d651b800b13ae04bc071805b0d4624e43cc897d0bc601f42bd81091baa02041f6882d08ea0a44158897909560a646658bb9187a032c05b809f01f20bec6ac80d50ada38946f48a330cc6263c6d58a3505c21ec4205817f06c6071450281b900620404454803513e6228449840358f6237546e080350f2e238c0ac8147078e02741098a211c6a1bdc04380b282ff102c17083e700860d342da81b304f101f64eb879912fa24e41f686a311be222c03e818513ca0a7a084c8db11a60612071ca3505c228dc2f181d30b9203bc30d859e80b7002c51b89d7025e02046658bb9187a032c05b809f01f20bec6ac80d50ada38946f48a330cc6263c6d580e306c62abc1b3889301e2237c20088e100b602046658bb9187a032c05b809f01f20bec6ac80d50016074c2b68e251bd228dc4eb86631b5616ac2d681af051628d46b7882d0c1a07dc4fd854503721a1c22b87af020237040f588a90f2e3724471884502d9016e51a8d6f0c1a0b840fb89fb00b606e434380c10e761ebc0e281eb022e04946e082031b9222a40a488e302b2051c1e3809d042628840ab8e35108a14ec03a82c9021205fc6ea8099078a0e4c2548263012a081a0b6c15902ae05960a3814f84260592097ca0d13da2712092c8bf07420e7c17c82771002122c2c081c681e3074c51b85e301de028c14580bd0522) (q (ReplayFast.packedGroup 6 0x238c3758029006d00d66b78d591b82313c5dc8c3d146a1834519854b1942322c5e6866300a20f4c2c2801b003a010a00acdc1002900ce07a825b094e21245198ccb146a37a40c58e3502760c6c00ccdc1189e2ee461e800b1466152c05b8c8b015a01b465080170f1a0fbc0d383db139e036c51a860d179a198c02880d9006a1a1c3d583f50406069405881eb1b92052447186eb00b60d240bc869680132ee461e800b1466152c05b8c8b015a01b465080170f1a0fbc66589cf146a00246f48929146e36ac18d80d7179a01440198e25001237a40058a35125236ac6e08a330a962ee405b8c8b015a01b465080170f1a0fbc0d383db1996273c06d80d7040622a46278c3d03a2254418d8bcd00a2198c51b856d0a620d9402089d1080a009406f88e302b201bc00c4033941a28246ac802b9c4a37040058a330a962ee405b8c8b015a01b465080170f1a0fbc0d383db139e036c10188a9189e017402f8dc90292238c0248029908a0d2401485af0d2e01540be40199b8236ac0058a350c1a28cc2a58c8b19422ee400b878d139e35bc19381eb1b9228dc627856d1ab2161434b834902ae084c0b4821f1c6a3924328820d041e088a004ca351252002200ac845069200ac09140099bd200cc00a8a370016096c51981b1199628d4313803904d214c41b2804113a2002437486e10dce094408b827704ea01f400c822b03360b4200cc40510ea35647128de91b82002c51a860d1466152c5dc80b7191602b40368ca1002e1e341f789cf189e30f45e6805101b2069c1ed80db1b561a1c0aa88a9146e017402f8dc90292238c01e8dc1187a002c519854b1942322c00c801b01ca05f44228076807b37a471283df063a2114328803c801337a45198ccb0c4e2f343318269001100ce6d58e251b82313c5dc8c3d03a2002c519854b016e322c056806d1942005c3c683ef034e0f6c66589cf01b628d406b8d59040622a401680bd03b238d403f8032802337040058a330a963284645801080ff238c3cb8149005608b2016ce251b82002c519854b177202dc64580ad00da328400b878d07de069c1ed89cf01b6035c10188a91ab2313c61e8bcd00a2004602e805f1b9205244718011005901f609480b9031a0e24190841f0ed501de34b869d00d100f60ab8e3500f900266e0800b146a18346d58a330a962ee405b8c8b015a01b465080170f1a0fbc4e78c4f187a014406c86871ab2017402f8dc90292238c4c7897312fa38940d383db01b605544548d6f00fe16140048697069201a434e82dd010a318a00aca35081628dc1768ccb01c20fc4202801505da28d42058a3701c20fc4202808112ae3564519800b0362096c04086e904a209dc51b80e113a204e437386e11c4a37a46e08a350c1a152c5dc80b7191602b40368ca1002e1e341f78ccb139e30f43138bcd00a203640d383db01b636ac3438155115200e44c7856d00ba017c6e4814911c6056403b806f10ea021c1458815105a03dc48481c302b61d2448a8192802b002c4c78a3703b6050c43882d112e625e44be8a330a962ee405b8c8b015a01b465080170f1a0fbc6d589cf01ae35642d48de91b82151c0468e251bd237040058a350c1a28cc2a58c8b19422ee400b878d139e02dc056806d07de263c51b81db028621c46ac8063034e0f6c06d8dab05a2035c0aa88a912e625f42d489e513da25e41f189d1031e038461e8c4f0ada1aa422a855511fa03ac3cb88e3002a00b471a884510a219441dd8dc9179a00f4125821a811b05d4712800b146a1834519854b191632845dc80170f1a273c05b80ad00da0fbc03181a707b6036c0aa88a9146e36ac6278c3d03a220840b78d6f0c721ebc06f888503d6238c6eb8dc9108a00b2043cde91b5628dc6e0800b146a313c519854b1942322c2ee8747011a18243be817d1c6a1a5c07e40819bd2002c5198ccb187a189c5e68051146e198c4e8898f12e625f403b89ed00ff37040058a350c1a36ac519854b177202dc64580ad00da328400b878d07de273c06c86871ab2017402f8dc90292238c71281a707b6036c0aa88a9146e313c6b785850d2e0d24034869d032a0b72020c3650239002e020800a80fb38942b6820a80d30584712856d02ee01a2035c98f02f500b6712856d02b2055c01640698426083410440678cb604f202dc6950e1a051c1d3809d0ada084a005c00b125228d2029c05d00bd013e08a896501b90126712856d02d9010e34b807e806f1a54386856d02c900d62b680d90d0e080c3cb88e308421c1c0a383a7013a084c34a88451b9207ac6ac805c806738942b68015944205640164011908a0d243d583f503421a5a005ca37002211dc51a800b10de0da441085c908160b8427d81f08017263c00886d5002a01a45198a350016100401a400b946e002c00887f3002a1a34519898f0daa01a4138803308ee178c244867f0b3a0a2c112870b12e100d617084b3023a02fc1b1813f04e2030439d81c5020a09440ea87408067275c2f186150ea6173c4e0842d0362206200aca350022002c00a840105c200cc1b4840b07e100ce0058011146a005401982e1006a186c2cf4035946e089c4eb87f3006a16742ad865b024100d651b822713ae00d40af8120806b28dc23b8227002a10042f187f31466163c14782970baa28dc2ad811d05c212cc060838106c6) (ReplayFast.packedGroup 6 0x370451a860d1ab228cc2a58bb9016e322c056806d1942005c3c683ef0dca263c50982210402004c00e89cf00c6069c1ed80d51b56035c0aa8de9189e30f40e880191c6a005406f88e30dd6016a00ec0a90dea02a412d81df0cad00566b78dc11ab228cc2a58ca1139e07bc00a401b8f2e05246ea8dd70f56372446e824b004607aa00cc00903c22744509898f146a28cc428819f0592019407089c5037e2494081810f105a0ce2009c009146e00440f08a35081637a4509813112f225f4255898f04021b94110831713a236ac30c8013001228dc00881e1146a28cc6d588071bd2263c1008a130032078451a840b0dca263c509822113a20804054825907d6271449287190b62007a00cc18b0059004e71a80190152096c12c83eb0dea271421781df0a8e1f1c33e855b007605bc05781910cee0ce407a8559105a1dd2008c00901a628d2004c009125228d2004cd5900222ee44c7800b0012177c61e825b1466152c6458ca1002e1e3466589cf016e02b403683ef146a28dc6d580310036004c4c780090bbe129c3e28a3505c201a2009ce250025006e6f4831b179a014402a804303da38d2009c00b146a1834519854b191632845dc80170f1a332c4e780b7015a01b41f78d5900c6069c1ed80db002228dc3058dab006207fc0048c4f131e177c61e856d1bd2189c4548bcd0cc6014402e81eb0696238c0ac804113a210140378557117e18240be8699108a055c109821f1c9208346b783d2802328d4494800b146a1834519854b191632845dc80170f1a332c4e780b7015a01b41f78d5900c636ac3438a37001200440098dc1131e177c61e8de905c2062c0198e35141a282418d811b0051004e51a898f0bbe129c3e282e1027500466ac8a350022356451a8929002500464948e251b82002c51a860d1466152c6458ca11772005c3c68ccb139e02dc056806d07de018c0d383db01b636ac34381551bd222a451b8c4f131e00242ef8c3d06362f340288011141a282401540139b82002c51a860d1466152c6458ca11772005c3c68ccb139e02dc056806d07de018c0d383db01b636ac3438155146e14c47128c4f131e00242ef8c3d04b606c42b68de90ad60104170840b04d20d944548bcd080a14044e88051017e030402e805f1b920524471815900de006c0be86970692055c1098169043e39241068e350d3a01d402586510d4a375c04283150026022403d888d06120c2c2c1815110b2130a00dc01b003a16d410c820f0c11002651a8929007a002c519854b177202dc64580ad00da328400b878d07de332c4e780090c92313c0cc807301b228d43068d5900ba031c03b80391bd2069c1ed80db146e36ac305804f00be0d2c47186eb1bd228d412d85850d32211401b81ed1c6900f65198a3505da00f401c4077801600246f48dc1146a1834519854b177202dc64580ad00da328400b878d07de332c4e78649189e066403980d9034e0f6c06d89291b561a1c0aa8d5900ba017c6e4814911c61bac1768039007a06c412d81331c6a005401b403d837604ea01cca35125200f4712800b1466152c5dc80b7191602b40368ca1002e1e341f78ccb139e00243248c4f033201cc06c8de9034e0f6c06d8a350c1a28dc6d5860b0d0e07fc4548d5900ee28cc1768039001101de02e805f0696238c02488450b0a1a6201ece25001600246f48dc1146a1834519854b177202dc64580ad00da328400b878d07de332c4e78649189e066403980d9034e0f6c06d89291b561a1c0aa88a905da00e46e08de91ab2017402f8dc90292238c00a8048807325fc51a8929146e1b544c78039008210144e88947073a02ec1df83e900f209dc37f8445120205340a581c08013002c1768a35146600f4253818105da30f4004803d001603d412d84a7109201a46658a33146e0c6c5e680511b5637a451a81ed1c6a010e0058a350c1a28cc2a58bb9016e322c056806d1942005c3c683ef139e03640d383db01b6182c34381ff1ab2017402f834b11c61bac021803680d328d409d8a32807b28d4494800b1466152c5dc80b7191602b40368ca1002e1e341f78ccb139e36ac06b8a37187a0c6c5e680511bd2002402a8d59007a002c4a88a351466269c0128041080a38946f4860d0a962ee405b8c8b015a01b465080170f1a0fbc66589cf189e30f418d8bcd00a203640d383db01b636ac06b8009146e182c0ff88a90cc615b402e805f0696238c0ac88690aae18240be8699108a055c109821f1c9208346b783d280ab38940058a350c1a28cc2a58bb9016e322c056806d1942005c3c683ef139e03640d383db01b6182c0ff88a91ab2017402f834b11c60124021c8450b0a1a6201eca35125235640058009146e19cc51a8041080a28cc4e88e251bd218342a58bb9016e322c056806d1942005c3c683ef1996273c6278c3d0c4e2f3402880d9034e0f6c06d860b1b561a1c0ff88a90cc6017402f834b11c621a445f85570c1205f434c884500d235bc1e94009977230f4005825b05da28cc2a580b7191602b40368ca1002e1e341f78ccb139e28d46e08009094e03d4424803d1bd224a409d818b146e36ac18d8a0d141238d406b8bcd00a23564014403d946a24a400482ed1b5600ca014c00b1466152c5dc80b7191602b40368ca1002e1e341f781a707b6273c06d8203189e017402f8dc90292))) (q (ReplayFast.packedGroup 5 0xf6c0138a350c1a36ac0a281551bd238944548a370026332c30c8ccb0006284c51a800905c602a412c81430f8e102c1c7859f100e04d412d898f13a212743ad800d0006332c5098a3500120b8c0548259033a274409786e5131e198432f865d10521d2401289070b1e0c7c0ee8554801b156c01d805702a6156407b80e9084e0e0400f85b10019004e6f48d6f1b822ee461e8137194228cc2a58a37002e322c5e6866303ae28d43068dab016e011406880cd07de033c0d6869b028a356400d88e30ada005401a8012800b00240028a34802f28d44948a370bc6000c4eb8dab146a102c6f48663179a2ee405b804501a230f406680971466152c65081d707de0f6c0138c4f00121274171860d1ade37042f4898f199606c412d8135037205cc0f4832f0d36035c30d80c1017e38d413b8155004603d4398802f003a005c4c481530e761abc07d81fd03f6001c01d819309220ac4185863f0f2e35641f888e30f5e0da421081eb0c2215146e488e111be0c7442283ab0d2a0b2c014892712561e8c27a827f18c9008e6e08d6f1466152c3318bcd177202dc02280d1019a32840eb83ef0d36025c1ed8027146a18346d580d702aa000c2f48ccb189e38942b688a90e0e35643d781eb1b9205244718a21042a0f1c04e81671c921e9442283490f560fd434b81a50125004e0b18009146a000c0b0821500260f1c71a809d014a008a014c491043a211450f80130b0a285a011c1671c4a08ba00fc009051e1d242c988d512b616f200cc7a5003100760d5800880271c3400940199c92059c04e4017818202fc0e28082802708440a083c7013a085c2b68e48801f003c04740118d0e35644fd400f946a00fc3ca400b8012263c00583bf04ee0e8a005c9d10de21bbc37983e9102d000e001800901e628d2001c003001228d40958777024e072a001c009146a1ddc30d8041080a24a40078a3713a206f451986d5131e251c004853108be0e7415b87270016000c1f4855504ee09ac35782510a12121c088400f801228d449480410eee28dc05f80c1088e0134003830b0012013409a849d07ca06f412d805702a6026c07484ff0a3e0eda005c98f128e1b541df4009801224a451a40098016002451980bd05a9002e6d58011001628dc00b81e11b8235645dc80b7191602b403681a709ae28cc2a58ca1179a198c022878d07de03545098013001e0b140188203146a18346f48009032e06dc03980531b9200540a488e308420062009cbb9026e004a00cc0091466012402d8e35014e011c07640179466044c0044013987a01aa008c01101a628d2008ca330226002651a89290012002c51b801103c2) (q (ReplayFast.packedGroup 4 0x10142a283f10562001c1cd400f80120ffc05a84d107d60b8451a400d83c20002005ca3713a222fa001c00307e628d2001c56b001200040018a37146a042c00781bd13e600140f3898f04ee2504005800d0d86186c4ee400f80ce186c0b84003946a06f400080090ad627cc008861b002600140f38277001e000a009c56b146a004430d806f13a200042f088c300ce042c48e8040802328d43bb8008801f079c07f400d8002186421d400b8afa0002002c25b026a043419740038b461182000ca3500060004004841905c6078a001c0011466022c51b800313a228d420c800905c6028420980bd04e60e1c1fb8769004206c427986570da6148412b88fb11d61504030800e8003004c51a8929000a28dc4e88a35001a000440386d100120b8c4c780c9077e06a41ce4005946a24a45198005146e2744006839d0ada3704006864917722f343318045016e0344627811900b2025c66582fb07b6009c6d58d6f146e28d43068011040638946f488a90012000c09a825b146601c40d8824d03d2186c71a800b0e0e057409481af0f2e356447187af144207ac10a8dc9078e211400c400d801a004e5198009146a06d4089400d946a24a451980051b8235bc519854b0cc62f345dc80b7008a034461e80cd1942075c1f780171916033c0d6869b012e) (ReplayFast.packedGroup 1 0x43fc800e800328d449480031466000451b800d146a00241718869001627440d8817303d228144c780050186250413b86c305f2024422b85b10816))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40400500000408000a000000004000000088020000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40400500000408000a000000004000000088020000820200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40400500000408000a000000004000000088020000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 77, 87, 91, 122, 157, 159, 175, 182, 204, 206, 218, 226, 229, 231, 235, 243] 0x808a40400500000408000a000000004000000088020000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j18.mp hpred)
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
