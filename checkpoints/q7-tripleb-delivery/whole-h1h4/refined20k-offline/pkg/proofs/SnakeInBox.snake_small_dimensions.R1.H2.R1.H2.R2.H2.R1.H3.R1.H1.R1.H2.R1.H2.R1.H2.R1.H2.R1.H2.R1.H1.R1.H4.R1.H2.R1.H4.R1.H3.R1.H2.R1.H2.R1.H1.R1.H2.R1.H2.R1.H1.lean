import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a324628c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ca31452865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1da1b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c629451883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0x11718f) (leaf 0x133836))) (.fork (.fork (leaf 0x101153) (leaf 0xda19426845)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17e2844f81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc53837) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x128820))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x112a23)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca1b432825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba3544a855)) (.fork (leaf 0x2022043e871) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62dc59833) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c4784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x10f1a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x13625c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4e821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2344580d) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b899) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10f1fb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ca38c628a5)) (.fork (leaf 0x10d197) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb355f2bc)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3646a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x5d03a)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de33c658c7)) (.fork (leaf 0xde1ac3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16228448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xd219c32829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19626c45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d439835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1be36c6b8d3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x19222424809)) (.fork (leaf 0x1ea2d452835) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1d439833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822844e891) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1822e45a899) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc33837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622b454831) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11b806)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c71867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021e42c839) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x4e01c)) (.fork (leaf 0x1762d4598a3) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be3446784f)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1be27c4d81f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x2023e4748d9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023846c8a1)) (.fork (leaf 0x16e2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1de39c678c7)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3544a855)) (.fork (leaf 0x20220438841) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x18620c21803)) (.fork (leaf 0x1722d452835) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3446688d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f22e45b899) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb5563234)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x10e1c5)) (.fork (leaf 0xea1b432825) (leaf 0x11e88c))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043f879) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c6588f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12689c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5589b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da334658c5)) (.fork (leaf 0x1d21c434865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14227c4e899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc2a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb155b2b4)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a232462889)) (.fork (leaf 0xee1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4b81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc29833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1722a453889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43582d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be36c6585b)) (.fork (leaf 0x11018f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d44c839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e478881)) (.fork (leaf 0x1622b448831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da39452865)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb956b236)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842f859) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b62744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba35469855)) (.fork (leaf 0x1021e434859) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7)) (.fork (leaf 0x16e2d459893) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de37c688cf)) (.fork (leaf 0xda1ac2682d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e638c59873)) (.fork (leaf 0x1c629c51883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c6585b)) (.fork (leaf 0x14224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc33847) (leaf 0x121812))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239c64869)) (.fork (leaf 0x1be27c4d897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023846f8a1)) (.fork (leaf 0x117195) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1da394668c5)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea35462855)) (.fork (leaf 0x2022043c861) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x101147) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec59893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de33c6388f)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1171a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a626c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec5583b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da374688cd)) (.fork (leaf 0xde1b43584b) (leaf 0x123896))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x114a27)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d42a835) (leaf 0x12a824))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ca38c52865)) (.fork (leaf 0x114197) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb4561234)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa33462845)) (.fork (leaf 0xd219422825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235462895)) (.fork (leaf 0x1021fc3785f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x102145) (leaf 0x79072)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a22c448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023e440879)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x13a2444688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c234466891)) (.fork (leaf 0xea1cc32835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622b45588d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3cc728e3)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b232463889)) (.fork (leaf 0xee1bc34867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18628c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124898))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227448821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63746d85b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722d454839) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0x12b826))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c456831) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239452865)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb8569236)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1a432845) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x104a07) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5702e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16224446889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec5589b) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e3346584b)) (.fork (leaf 0xf21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c234467851)) (.fork (leaf 0xfa1d439865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1b235c6a8d3)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae33c63847)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2d452895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021c436831) (leaf 0x12789e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3346288d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f22e45b839) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4568a9) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb6565234)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce324638c3)) (.fork (leaf 0xda19422825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b23544a855)) (.fork (leaf 0x2022043f861) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c6588f)) (.fork (leaf 0xde19c2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746689d)) (.fork (leaf 0x16625449883) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1181ed)) (.fork (leaf 0x1822844f89d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x131832))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1da2b45282d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1181e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1a433847) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23a473869)) (.fork (leaf 0x14227c4781f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3646b897)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722dc53837) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1141f5)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2744a815) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be344678cb)) (.fork (leaf 0xda1ac3284d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc71873)) (.fork (leaf 0x1101a1) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x11318f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43b869) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c460881)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xba56d236)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0x12c828))) (.fork (.fork (leaf 0xca12422843) (leaf 0x85)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12589a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e638c69873)) (.fork (leaf 0x15629c51883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215429845) (leaf 0xea1942a845)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23a473869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722c454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x116a2b)) (.fork (leaf 0x10e195) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea35462895)) (.fork (leaf 0x2022043e841) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be33c6384f)) (.fork (leaf 0x10416f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1131a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a432829) (leaf 0x123816))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f899) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x1822e45b839) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d432835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ca38c62865)) (.fork (leaf 0x110197) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11a804)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1a432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x6a054)) (.fork (leaf 0x1e62d459893) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x10f1ab) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1d239c728e3)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61d439853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1111a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f636c5d89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x124818))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822c456891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb7d68236)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca31461845)) (.fork (leaf 0xea1b434865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1762744d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x102a03) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5602c)) (.fork (leaf 0x1762d459893) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2ec5983b) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1101e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10213d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1a233c668cb)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12222408809)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021c436869) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da374668c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844e899) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722dc4c839) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432835) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3a472865)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb5d64234)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1181c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3646a855)) (.fork (leaf 0x2022043f871) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc59833) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0x13625449883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc5583b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x10f1ed)) (.fork (leaf 0x14227c4e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19416825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e234466851)) (.fork (leaf 0xf21d432855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1da2c45682d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c69897)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2e45b897) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x10f1f5)) (.fork (leaf 0x1d22a453889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822f45d89d) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b435865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc718d3)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x11218f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2f45d89b) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43b875) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c470881)) (.fork (leaf 0x1e22c456831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb9d6c236)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19a31461845)) (.fork (leaf 0x1021842f821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e434839) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x87)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b43282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e634c59873)) (.fork (leaf 0x1c62ac51883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215429815) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d239c54869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623445883) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023846e8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2ec5683d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1aa3144a855)) (.fork (leaf 0x2022043c841) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x104147) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021c437869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1ac2582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x106605262))) (.fork (.fork (leaf 0xc214427849) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc54839) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1942a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb4d62234)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xea1b432845) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de39c71867)) (.fork (leaf 0x1422744d895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235462855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x103145) (leaf 0x2102202402803004)) (.fork (leaf 0x1762dc59893) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de37c678cb)) (.fork (leaf 0xde1ac2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x340580a012223846010) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a432829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3345686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2444688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c234466851)) (.fork (leaf 0x1ea1d439865) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622b45582d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2844f897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722dc59897) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x10d18f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc33837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c456891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb8d6a236)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1a432825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021f43685d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5b036)) (.fork (leaf 0x1762d459833) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be33c658c7)) (.fork (leaf 0xde1ac3384f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219c32849) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e234467851)) (.fork (leaf 0xfa1d439855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762b45582b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce35c63847)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15222414809)) (.fork (leaf 0x16a2944a835) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2744a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1422744c821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a472865)) (.fork (leaf 0x1422644a889) (leaf 0x139842))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb6d66234)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1b432845) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de39c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3746a855)) (.fork (leaf 0x2022043f841) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62dc59893) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625449883) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1941a825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d42a835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da39471865)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1a433827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1181f5)) (.fork (leaf 0x1722a452889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be344678c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b634c6585b)) (.fork (leaf 0x11518f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x20230440841)) (.fork (leaf 0x17a2ec5589b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20238460881)) (.fork (leaf 0x10e1b1) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea39452865)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbbd702de)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc06414893e85ff238449f42fd94c60bee0f58b0c85f32b3c5508a5515d90bde0048ad514c22bd217ac8b3179222da179c9d713b2072a178c8c3117a073a177c373127d0bb62b388c310e90bae3158b0885c7253c17142e586f20dec0e442e392a6073a16fc62f16110b4658784f7011e09aa165c13702720732164c8df11c6072a163cb0f04e62d9413742c186e20db40e442bf86ee0dd40e442bd9f6e3f1a11bc2371bf50ae611b8df8856b08dc6fb42af846e37d2153c2371be507960f28d0e85370794686429983ca342a14bc1e51a110a560f28d0683eb07d4680429183ea33fa146c1f519f90a260fa8cfa850f07d467c41f983f2338a142c1f919c10a0e0fc8cde84f707e466e427583f2336a134c00b19a5099e11d8c7c84cb08ec63d4263847631e2130c23b18ed097e0fd8c5a840b0814625425d840a312211ac235187908fe11a8c3a83ef30b411f81f7183d096e11f8c1a84b32c0c34f4257960e177a12acb070ae9094e55385bb0e6909464158a20849f184456d87b4846f37bc0008df083ff079c58641fd98a6315404341f999ae075466c41f599ea33dc0bacb0d02ea1abc58741f39a22344c0d5c1ab1619079668181d91a09032e30580cb162104666618cc1192e2d5464c410d821a32b2005c00b197a32b40f1800b047208ec65e811918da31f4647800b047607ec65e8119197e32946538c971932322c63d824f18d5078e6408b53190504666568c63168e3192005c251023208ec63f823918e208dc630820518a207cc0f281f503f207f40f1800b1f8a3f0c5f0400b80162fba0f1c1e317f907f60fe8c0683f307e460a41f583ea30920f2c1e5186907ce0ff8c42823308ec11c81fb040a08d46498c951902320c63e8c6d18de318c62e8c4b187a04640fb81f3183a307c60c8c0d0172302a08ccc2d0232309a128c23b047207ec6548cab192e32641218c8f18fa31bc127cc5b18a62d0462a42439932325c6408b4f190508fe11f8c0903a2302a11fc1f3181908ee63981d718e908e60fd823718bd07ee11c823b03f607dc0f98c2f186230a460e8c1f183230340548c0a847708d461f4239840a313211bc237046a07fc6204237840a313a11acc37000630e2102cc4503a6311a0ffc1e503f630ca0f2c1f503ca308a0fac1f903ea304a0fcc1fd03f230120fec1fd03fe3f0c7e08bde83ff002c5f641fd83c62fea0fdc1e503ee30820f2c1f503ca30420fac1f903ea300a0fcc1f903f63f047df8bdc83f7002c5f541f983c62fe20fbc1e503e6303a0f2c1f503ca30020fac1f503ee3efc7de8bda83ef002c5f441f583c62fda0f9c1e517fe07cc0fa8fbb1f722f5a0fac00b17c907ce0f18bf283cb07940f98fbd1f762f620f9c00b17cd07965fa81e3960a2fc2005cb0117c500260048b99001507860048b970015077e0048b95001507760048b930015076e0048b910015001e0048b7f001500160028b31000d07660028b2f000d075e0028b2d000d000e0028b2b000d00060008b29000507560008b270005074e0008b25000507460008b230005073e5838b03163907365828b011635072e5818b07163107265808b05162d071e0058afb001107160058af90011070e0058af700110706579800a837f2bc400541bd95de002a0ddcaeb001506e6573800a836f2b2c00541b59592002a0d9cac70015069e562800a83432b0c005419f94d6002a0cec9c70015066e4218006833320fc0034197907a001a0cac83b000d064e41c8006832320d4003418f9062001a0c6c7fb0005062e3fc800283131fdc00141878fea000a0c2c7f10015060e3f5800a83031fa4005417f8d8e001a0bec6c5000d05ee361800682f31b0400341778d7e001a0b8c6bd000d05ae35d800682c71ae4003415f8d6e001a0aec6b5000d0566341800282af1a04001414f8cfe000a0a6c5f9000d04d62fb8006825717d400341238be6001a090c5f1000d047e2f78006823717b400341098bd6001a081c5e9000d03f62f3800681f3169400140f78b42000a07ac59b000503ce2cc800281e3165400340ef8b22001a075c58d000d03a62c4800681cf161c00340e18b0a001a06fc583000d03762a8800281b7153c00140d78a9a000a06ac54b0005034e2a480028173151400140a98a86000a053c0070a820012052c0070a7e0012051c0070a7a0012050c0070a76001204fc0070a72001204ec0070a6e001204dc0030a6a000204cc0030a66000204bc0030a62000204ac0030a5e0002049c0030a5a0002042c0030a56000203ec513001101be282800880db13fc004406b89fa0022034c4fb0011019e256800880cb101c0044063880a0022030c3350009017e197800480bb0bcc004405b85e2002202cc2ef0011015e176800880ab0bac004405383160012027c189000901360c3800480930614002404583060012021c181000901060bf8004807f05f4002403d82f6001201dc14d000100e60538004806f0294002403581420012019c099000900c60358000805f019c000402d80be0012015c05b000900a602c8004804f015c002402580aa0012011c053000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2c3a285c6e51615142636f8b0a8a0f1b9c58545058dc22c2a281c1e115d914065468b1489ff2a4458a44fd95122c5227dc7b1162113e65498b1489e32a3c58a44e9897a2c52272c2a316210a961528b1089bb074c2d344cd8f662c42141c7ad1621098e3d48b10846b002428b41e38ada2c2a059c2830166332c6618cc103c602cc66581191982330c6668661195a32c464e82351902032c64141e3827e2c22059c4cd04c632b40f184dd099a02cc11a8c9f190a098425181fd04ba08fc259825b182e2cd460c44dd899a2c2464c8c9d016608d20f1cc97193a078c11a40b3990202cc64144db9d6210e475944d7962a1c6424440c7818e03140e442ff90560bfa268cb0d034a05b40ff4395961215a41ca44b3896630aa131c26319690d761ae8f8c899f0d747c544cd84c632da0fec1fd18ad128e2518c668997033410d81ea86cb397c1b28e6083d7074c1b881ea8983365c3ae8d98897f3ac44aa8eb28973365c3b18d98896b073c00281cc892737540fa8dd285d336946d38d971b32362c5be8d8284d3397c4628e6084cb1d1c587425f8f7a1eaa0fdc49103f5090e1788493039d08ee06482a883df07bc586423995422a6c59041fb88e22e1a0fcc951129a2c820fac2e916190796118822f0391043623e8428820f07442a940d1961e1aac3ab874a801712d425c81e503ea081467981f904ca097c00581fb047208ec6698cc119aa32041218107190632046618cc118a6315406886171611041e62d8c6f021a3204660810718c5043663e8c6b18f63244652810d1971097e12f8c8b04d20464650426584d204641328ca51976002c66a44b983e6347225acd2f1a3d0a160f98d1a840b0a1425a8263197608141328ca6896b33441318cb5195a333c6618b571981098e1028ca31942090c11ac1f7190d08160fb825f191907de13184b50972081411a84b303ed12e60fe8c58896b128c63444b3984e014461444b19bc2001c6f144af9c36001470e44ad909a38aa255ceeb08023bb2254cf5d09023d7a253cfa703c23ea2133cfaf00123ec2132c25f1922099c251823918d9097e13284a703fa097a253c4a318d507ce5858d1103e62c443678d12894b38344168e0e84d709ac58744a398c6024463244a19982330c33a866f039d127e72c8e6d1cde397c7308e53171a392a0f5c07b00e1079e2ad8626807f2c340f3803f03d512760e7849b83ae073224cc5630dd1124e4068878891f1d643ab82f089173cf422c8f3e89132c545448bcf152109ce1398b0e890f00e401a8248890b1b8c58541ab83561b3c58844838cb6073a23fc2110426072223cc7c7161511d6415894888e7084c038405180a22c32237c44f08a20732236c4d309890ca64a48329127d09e613c81cc88d70ac416287aa88d319b4590445d9e7a28dc79f424d84922cf4126445b89d20c444fe842a88af0ed426d83110735115633b8679164111362d8862688971bdc3798b2088931bd437d8b20888b2c4436587230f55110e3b2875f1641110617881cf100221da21fcb110fb21c643d7443d8f861eaa21cc96512be073a21bc8070867139c1ce42fd961a0bf424c8b6103d9108e3b48b20883328e451f8b20882f046c4a44415866a2a22209c2f110e5103e6a68d62881b365c13e8d98881726cc4c54409961e1aac3a344078b9a1d321b5c6ad07f50cbe584836b065e1892095cb0902560484312429f853e2c42202c45f163d100e58681f116c60bea1fdc2f307ef28945e48a2887e3123458f438187022c2a19bc159066d0fae16d813287d32c3c585815d07021d3a1efc6910d110f4646983d087b70bcc51243d99ee207747b943d795ae2bd2194c11b06510ce658882d706710f4e79e8f3f148a291c0e743d18cbe272a1bac82b06e90f3e170813286671f0c19943cd968a04b21e5ca8d17822a4a1dfce831d310eee77c81db1df50e8e7c883a287570b6c09643a985e221da1a9c3531f350e8e1a98f98873328c45178b20872f134c26142a196220a845b9829c872b2c243e185ff0c510e4e3558a20872322744458872871b2b5c3ee8af482e32c2c37181710dc10de61bc8b0a871320840cb8a2286d7048c1b5438182f605dc36f436b86d6073a0aec15d16150dfe2fd85a686f305f40bc86de86eb0cd449f436b86ce0664437436987422e0c1d1436782460caa1b1c1cf05e2211c400887486bf07741af43619e7a114c79f435f88ee112c24584ae86bb3e1c2748f8886b720ac49f43599102224c439435790e22f2c437435592c22c821a9cf9503be3e5a0aec15d02be1b7a1a8c7250e46072a1a5c2f315110cd647d833486931eb45e087b2868b23045268872868705340e743418e3e1c740e5433f96121f0c2ff8626867703e40e54339962208a414e4337829e1b8219ac8f9039507c60f88b0c86672c443e9821d053d0cc645f88c116410c7618e8b0e865f04d417881cf032a21ba196c42d170610ba195c195039d0ca60cd81ce864f22c45e588ae862f2c243e18316864b0a84588432385e6094214ec29d16210c8658787190e8d0c7e38c8b14812302442ee8b0e863b1c64183431b908e0c664018870862f2c244ca86090c4d0c560e782f1103e22da189c4290862013422781cc86172c340b9849103fd064649f819112890c1e3a38b0e860b0754388868f0d110c0e37686f305c5) (ReplayFast.packedGroup 6 0x14e2315c4d909d118a658489a10ad22c242dd87cf0a490b6606482d90251173646788cd164102ee2e68b0e816f02dc05d81c88c4f1ef430087b4892f298c24b88ae8c4b03bc284426f84da2d84137461f845a08ac2e7461b8d5614e22e3c2f10eca171a30cc263176e147a30bc2230442173a2aec55d020d182e16b82a88c031b3436581ca8bfb157c08345fb82de14522fcc6cb07bd17de0e782f1104222e22fac9cf13a2072a2f9c8050a5917c60d48b0b0f7a06ac26645cd8b9a1d6429a45ef80a610ba2f6c22502a117ae15880bd041e0aa22f4c1c908fe05422f3ca33146a073a2f1c1a9161606ac21e4397872e2c522f0c4d900f60e722efc22d045607222eec16d0a29176e041839c8ba7134c26245cf869a0d3c0e445c993a627540e545c786621d7c178458393a60be6412852c83c3264c0f087d105f1160678c8f2c855f3c2c77082ae8aeb3adc765456d9d1a3a9a2b5ce8d1d41158e7328e7a8ac338ec72744ad9c763952249c493095915566ce8db28aa736746dc4551852a361a2a7cd711b0d15366b88d8c850f0a1c6b144b19a4a34fa0f9c1f31a7112be6928d38895712947a085831e55129615385831e5d0a9e25282a70b023c32252c4ab1e350a9e15382af0aea3b8a153c2890ada3b32144c25d0ad63ae212ec25d0ac63a8a12ec25d0ac23a3a12ec25d0aaa39f212ec25d0962399a12ec25d095e394212ec4a504ba0a241538e04894b129471e425d8a9609742a98dca8a9715242a88db48a930f442a78d9e87a30a542a68d88852b0a542a58d72852b0a1c2a48d64850f097c14a8d4e84bf07cc1438d3a83e709d40f98d2683b706a458881af04be2c2a05ac99d03b60f42038c1d3016a01e4113807086ff23ec2d781d30e2617541bf436b812e024c1b5458d8fa207844cf8a5515662bb22bfc9c30afd15f653286a28af329942be44a995821aca253cae30bc50f66571857885372b7c37f41f783ee0a6a11fc1f7196208fc2548cc884eb07dc13a84a719650d761ec835c8b1316242c645c59e763d322e1cf391e99170679d8f4a8b7f3ce47a545bd9e263c9a2dccf131e4916de76b82b88b5b3abc76245ab9d5a3b122d3ceaf1d8516967568ec28b473a0c74d45a19cb639c22cfce5d1ce1167672e8e728b370a6472342379b7e08da2cccdc1046d165e6ca8da88b2b364c6d445939b2a36aa2c8cd6b1af9002e0058d5a853732c413a41f7853607dc644429b990a327a133cf9f04cd0a467ce8266850b3e7c7d1425b9f3a3e8a059c0b31a85002e059800b1a89081612d8d2881671644142829b052202cc1028cf08b23096c696458f84b634aa133cfa104cd0d4e7c9835286bb3e141ae458d9f060d72267cf81099d162e7bf84ce87b33d6c1ec45899eb20f62259cf570965161e7aa84b289473d4c25145859ea2128a2c1cf170957160478442b99dd20ae215acee705690eee77283bb09563bca1ddc3bb1e0116062ba85811dbe12ac777458187763bf22bacec90adb3ad42b5ce9f0ac73a2c2b0ce790aab398c258ce4d095f129471c42999c160a6214bce09052d0a36703828c895b380c14444a5854e12b42578e01094a3842257c4af1c3d12b62568e2c846f374411b427b9b9e09ea130cdcd04c1124e6e4825c854f154c15384b11b8e124c6eb44b1896237922a9cdb10aa3366c2a7cd850a9b35bc2a5cd610a93352c14acd37050f07cc6914275998e08fa0f9c4a903e60a541438ce9198a09d20f9c1f31a2912a665784a7990a326a0fecc1903f90af660b81fc84cf0af413384a71f59099e1338fb4857b0af425484a71f5512a61338fb287b30f647b784a91ec90f661ec8f78896712cc7b684a91ec512ce1ec8f768947128c7b584a91ec1128e1ec8f7485730ae42558ef685730eec78242b5856a12ac77a42b587763c0a157c2af09563bc2157c3bb1dfd0a6614c82af094a3862157c4af1c4d0a662568e34852f0a5c14c84a51c2d0a662578e24852f12b4719428d851a0a5c2528e14852f12bc711428d895a38c2144c289051a1294709428d895e3882144c4ad1c5d08de11b82890926377a144c4b11bd909ee15c827b0926377213dc4b11bd5098615a82610926376a130c4b11bd10976157825d0926376212ec4b11bcd096e12d8299016633b4146425b83e6346211fc23f052e0a2413d8cea847f07cc68b41fd84c2128c0fe825d047e096c25945479ece298c7b4447383a6023c239415183aa06940b681508a8b074c03b8070880310044b683d48a87074c055808f00e1130e58a84d3098506c6064822505b206c415443df83aa0f7a1ebc1d5034605bc0a8400980120f5a226cb090c0611321c6c009071915060fa87e28a7f00b401381328a7b2c243148ba505bd0a8e588829f16d60a8a19bc33716150f361e6813086930d24588453b89862c5229cc74f161d14de3a58b0e8a6b1d3458745338e922c3a298c0070fe514be3748b0a8a5b00043ff452b83ba29b2294c1df1599149e00288448a23078428840ff81fe2c22292c6271611148e3128b088a4318a4584451f8f5e2c4228ec7ab16210bde4d882f684af024412b451b82ea2c1c35845198006165a28bc1db139514560ea81508a270764364450f83a601c207dc0fb161104060808b0883db07b458641e983d22c32286c1d50d1109b61368b0e84df09bc587427184e2))) (q (ReplayFast.packedGroup 6 0x238458a46938d261432418c42b086205942408504905f08a436d482d954e1c1c54a47fb8b661fea065c0cd0a1d030606080cb161104c60978b37026116de2db85b890533aec40ec7811d9e0eea137cd4708923522125c26f161d00e601a80390495206e0be81ce90333ac41db8eb28287330c0a18cc085070a0c5df851c8aeb397c5c68e60855f15d415742639622098c5d784fa8cdf04fc3378b08902f1c142eb862e8c0b18142d787050ff5205658585690fa61412408ceb10dca3aca405cb0f1b0213046c58da08e8f2c2c2b48746900f03342e7479d961232643ce427984ee09e23ffc36f09b2131238fcb0f0bae1c7c18347fd91e223d40e547fb91ea175c26e47f99b2e366425c876d16411fde273830d0625199e23d866685d3369c1748d811b15156e2ad810689170af435e81ce880b3cf479f848b08091dd66cb87751b310d0e0b185350686250a3fac2f3152902b60438317010502ae05580ad03911f2623081cd148a1f223f9ced31e6a0ad43f8c77f1e411fbe30a861303951fb618687de8fd7024449f45fb834a17ea3f4c997131e0e823f3cb110c2a1f3a3f1c9ad127d1f8638c8a948fbf0e9459f839e887b2c44300843c8f9f025404287cf16211f463ec82648f9f1ef4300851c8f971c6454a47c98006073a3e3c8290a5909c65528a9484db2c3c1388b4504d91f0658681ed166e07ba3ddc15b08511ece42785f280570b1412340238056008c0f6474f962207d4170874f0c311ec64d684748f5f208c4a147ad85c207fa18bcb090ad20c5a3d5c9cd15291e8e4e687a28f5307d417d433b81020e82019c12d006604a206ec0dd03160cea3d1c33515291e7e1348e688cb30f9c1b98644890719642414049848e012412544bd962a134c25e434b86962c523cec0f504e91e6e30786cd0ae617f202dc4d90739015602d805505f51e2e05880c91612032c26647898b9217ca3c3c99d134a2c823c2c3110e4e14b236bc5470dad19262a38648894b0fd478381fd0d621c8425245b787ea16da157cf0707ea0aba2c2c5470b090a9e3908f0707ea07f435882a71e650eee1fa83ba8b1f1c842c744938d62124a146c6b10519152639081fd0a9236e214bc6b1052d166e358859a840b1c8410240b38e4202ca2a8c72103fa15421e8c72103fa0f4212ec1fd0d621c8412e41f383fa1c840f9454b8e4207f42a5478383fa1c842a48db2850f1c840fe828684bf1c840fe825e84eb1c840fe827482331c840fe8118852b1c840fe82951b19164600585908b13151c2c4435d8a8e0d72259c5470965161e2a385868b7b3c1c2de45b99e0e16e215ac3f505690ae61fa8ed905711e067838f0e8eff3c1c788477d8c06181c0e54779934a140a3bbc40d1b491dd63bc8775039d1aee41386ba8ee712440b781fe8dbf2a8c36f477180be07323b7cb0b0a5e2ed4242476983d22db40f847639b2e0a3c6cc47538106139c1cd4751962a1c6427e474f8e322c3a3a6c5d112850a8e58882b105451d2e1f383688cc3330c3308cc08e93179c4e683f6887f2c4438c8b11087e1f645db87a8854b2c440d482d705491d1e3e785048e8b07f43908d35050d1d0e42a8741935a262a39ecb0d05ae05cc0f7473986ca394c71b8e3e8e6f351c37a8b0a8e5f14cc5dc826487330fdc415839914c22882393c8471096072a388c7c301062c22005c7211a3e1c44005472199ca059467343f59dba3b6c1fa8713934e2c22388c20501651bfe400881d0a5903d6661813f1981038e07a80b90395036607180d9073918e631c8b0e831f06540c789488def021c2dd83688dd720ac51646e9962206a4373c2db0541064e439819310e11b9603083b70399131e26384c48dc70b6c586465f85e2197c0e7469d85e21a72370c2f1039e203c43c46df939a1402344c68910f11ad646186b48dbb17643a946db89ee1312038c08f00e1199e23b8b1e8ccb2c4416b8666823724fc33289490236073a36cc5d9127d1b5e79b85c50c921b567a38f4906c23ca479844079a8e082c6a442bd9b2e1d9c6cc423f9a6a12ba0fbcb0f05e2123c203411983ee046411f40fb83c615a407d41fd857a078c0fe46d385e218f2368ce3f1ca51b3e6a386f11a91094e3e78252805303fc01480fa8d5f1abc58745d58baa072a364cb0b0d2a1bc428346c79e3a3cc2362c76b039d1b0e12d82908d8335b46ba46bf89aa131235ecd970ed636620b1c53502c6099235dc8030a590896112822703911ae610c821b03911ade4598bc711691ad62b38a570c7905fe0b1817f14451ace7448e908d6337f41888dfe87eb3b6c1fa8edc8d5f17444a2814d0a691a964a4811b127d1a8e6cb87751b311a8615b82ad163d1a7e345850c8cff1d5433f469d839e090c4068689973e21da343cb0f0eae186a342c57305e91a0e28681ca8d030b6c094467f8eb62c8233ecea91d7d19ee2eb81ca8cd32c4416d866783520a72332c81f1292066445c46358c6a0b8c4a2466385e2073c40f88b88c6b174431a465f901e21d2075c50501d6141a32eca5105d9195679a8f468c9b0ec40e646498b12161c1a9858b04b60e8c14846478eb2073a16ec2dd163d19161ea8b888c8335d46c5463f8df2142231ec873178621d231dc5b309b918e63ac85d10a6918d617181cf103e2522317c5af09b903c62b3887301e21212316c17f02d6) (q (ReplayFast.packedGroup 6 0x24ba4c3c005094124be6c0880b1b1624ba4c2cf1d13033a94414497f9b6e0982039c0730a1d052e0a58b1e92f70334154454b8a96124a4bcc5bf0fe2195632a84a292e7118423181cc8dcf2c4406486e68eef0bc43bb496f8aca21ca4b6c2e30cc6073c1788bc7101a149a349c6ad0d25183630681cb0ae6041a3ddc4d50f750d961b28e3687db0fb428845638ac2158a4b5c8030f8d25a658a836f11ed0a066cb82811b31259e0b58a2a926b033448cc15b0a29173672f85cd1cc1241658880c90cd1235e34a852e9193254c3a647178e2e216a459c14d05e1216e2eb885a85f3202417c42a5858a0a92455cb11041e0a92358c35d099e1ac243ec8e111550a2e6cb828b1b3118ae58a836f0c551dde31e856504851d160eb81ce89df24d40e744c789de131a390ca3d14862c8236bc8b5174222e2361c8c9039d1ac61a983a30d8516067948f310b01162e2c583a28c933e3c46b45479f1e2464459427b92321ddc482827a846f24647c7823689573e3c36b44a58eee24143a244a39f1e19221fac777120a246443e84a483fb24643bb890510fa151c3908f0707ea1ac40fe84ab09450a9e48c8777120a21f415345639232158a2a4c9050eee15222d1c9190b450efe48c83be8aa324143bb855087a324143bb83d084bb24643bb890510fa09720f9c90503e5152e48287770a951e0e48287770f050a1e4828777050d097e482825e8233241408c440f8eee103a14ac777120a0a522c8c7770b21002e3bb800b1ad635fa1a9cf8f06a50e8e7c783a2929f246473f494b8eee35a249cc7771acd24de48c8e80926b20842fb8ba1116924ce4dc85710cc5191e4158a2a8a772c5429d8b7909d10b4e3ab864682830304064851e811b0b4c0a0808c926310346c0492f9b4635b42a7492d8eee241468f82868aa7154c130424782b6091a495c4f117aa222220dc41b083e0e722bac5751c95246673a83731ced0ba66c882e88ebb134c27584f085d70bac5ce82de85031d741408b0e85170a3c14581cc8eef357410b8d5e8e372c3c6c18d8f0eed087e58a84d306de13a210bc21f16221c6c10b8b0e922b2c541b784bc885b10c45af842c922700ac1a4490f8fe23cd2086c30f021924262aa8492920f15ac157427f9b2e09fc6cc479d82b6054213ac90504ea1e72482cc810182320a283cd771b16141a480c3bb1cad23fe240843091ef134c25e8b790a7523c61f380b107a91c26384870b039519860b0824884eb09d408c86611959182e0d4860a853b0d041a8829d161d23be0d281ad05c90c4e0e6830d062523ae1308da11b6d144e3af851290a7013c0e642b582ea288a144c81d1e3900d61ce8035074909ee43e82b50e421ac40fe82891da1098643e8260846f21f42c98d91046e36942cd8dbb0b4209ec1df83bb0b4a395c2db8e6d0b7e3a044298648892721f424948e990fa09ea2ccc87d0b31239e43e823691b7134c21848d98896142246bcf290fa63cd436b85c51e3a192478a845d1e8d0a7658882d70539064e240819311ab15a458548d3961226842b4852491a32c5455388e10a01233e58a8adb11e613f2360c16108a210ba035cda505d21304360406980d601a421748cd85e2090c2b3863c848f139c12348cb8902277c21448c78bae216245dcd470df2352240fc81f129e252240dce5f11a23982283c40d1b4103ae075881b0a0d22ce43e8f290a9a36846db82611c7e394c7348e7f1d223a9475d881d0fa63cd42e2854f0aaa124c2b085630ad60abc78f8f311e92161c1ae83530d860e8c26785850b033d0c7a2845d1e2a1602458cf3d1e7e291c43d48ab95461eaa450c52f173e141a44fc7b90f8a2c8244ac005039d0136026843087bf27541ef4893812214da448cadb0f95223e356850c91132c5447e84fc91072c3416b81a9061521fe335867107a521f66e282c51b8502ce0598d351a7921ee79e87c91e7d21be303855c8d071724341485d81de073a3f4c4eb15460e8202cc24700b20922387cb710489183e4c789970fd2017c1ce44bb8e021c343878b0f162a13dc1b784ba8c1b183430781ca90b716c426e4859927e2f344a041e983520aa2012c025005a07a242bc1e50a29214e74a8f4710a33aa479a8ebf10721fc2305c20f0c15213e2ff87b4860323e41804845897e3aea1aac95906a9048e091813505bd208e17181cf1046252214fcb11056202f414f477f9622032437445979b2e0a2c6cc45938b2e164c6cb8d991b1e360c5be8d808b7b263c474898a823f148408f85248b730ac410e82a887af056c1eb42b9857216f2146c2b90b710986130828c816702cc6ab45bd8efe16f23e9c77f1e450a6615a8eb71da10a5e14b86b1053239223c0c2971c890eee14b8e42856b0eec3c040cf9daa0ad2066c0cd019d0b1658582c50fa62c2223cc60108f21ed205fc7ef162202fc16d83248f1302643c44843856202f40d4860a905b238441645db89ce176a3a7c2db0e9d21062af8b0a8d77211c35d4773834a1dca21bc803086d160e47c85828bdf05542f7483f89d62ae23e4c4630f911da63b48b0c8c33186458847378e121a3c365850c89631cdc6a4412f8b1e12c2046c08d025d1fee38287fa8e5f1cbc587483d937626b406483d490772a9c27846df962a238436f48399da60ad241bc2b305562c7a41ac8e11289033e06781c89067) (ReplayFast.packedGroup 6 0x9e41254b27820614d23c1cd830f051c863908f3c83e732b407a81f2964b2c244d0844c87af0f5c2e747618ec2171a591c49108e118de4dd80910c6e02c409f81308e2738dc55b45cb8b9613721f7c3ef0e25267e00682bf00f6143a203cd471a922c34203899e8c9f02443278128963b2c5438c84fc963700f402287c094ef085c151493190562162473ca7707ed098613a858f1a7a276c257840f11ce35b41e882611262154a58ccb09134215a429142859092263a0c6c47b05860a120abc9a10ad2055c401818c82af180c3e186010efa055c282418d831a21c2557cf430b022abc4e24b17962a0bcc244404d809a10a2055c0ab03912c4e179888e8157272c055807285a71a541694a6d85b629b2573c1f515cd22a60b488a8960f02440f5484f8fb21c644274b05842a3602581c3bf0b4908d617382348497022c12545038f8a140a572c6cf1176073a16ec60115c90b3616682dc96031f540fc4aff85c213424a8c6f50f8120264e788088e1f0b14387494d92a2253257ec9cb14b52bee263866695f311243b44af78d420aa257ac6ad0e6d015e0b7877300ae07b23cecb150e1a2a9c278421184221e72579c1c908fe1e72578c9a10ad20d5a56cc7c315b1213e3e1884e95df2c5438c84f095b31df428e499f84060732281c99f0a0525364a682e30ace2b6241dcb150e1a20ea54fc1eb03911c3e387802a8a072b4454f8502802b05540b3801489c706a427185f095db0b8418547fb8c261fea575c52916412ba61158150959706b456540538086014c3e04ae782ea07fa572c6910a0909ae58782e104d52b8e11f8d1e95bf3d3c2c348a984061da2451c8a9114628aa56cc44b090914ce2998537177e2c3a56ac0910a8b088c2a2426b961e13dc0b9826a8e131ef4384851c847f04bc11f893895a70bcc3e34a59807e29622dcc0af0b712b3e0d2822102de24620b0c27702c12b36354869e949f293c79e4a57835a06940e480c714ad2b2e0d281c882c3058412645b983520b6c2dc4ac993ae1aea544cda111d129a65348b0e8d4f0eec544468d80a20c9a341c6a70d1a1a0a34cc09f0d320b4a563c7d50a712b162ec85348a8f252c7548ebf0a8d2b0e3b187c895831ae40f445a39cda168a55fc90909821c5a55cc7170aa213044844ab79c9609a42b144e3976613ea1f0c3e107f20f52245c7190a010fb6245800305150a1627183ec84cf0a141334945928a2f1c4a14ab3812204c2205cadb081502fe4eb89d9017d2246179889093e73a4479a8ea513e52abe40c82ae85cb08541a782e50b9d2aae10a87fe881718442054aa985e217dc2b882f495273aec06743399622033419c42bd857a12822a3c8390a8d1ece3c08e568a873af406742e585ca299a116c22d0a8517d62fa87b303952a4666184551981202640487c685a71c041698734951f1a34286425b84b60a42546ce3f1017202c4bf48c9978e2322545c119095d2a2672b8a7b9cda252a538ce9d0ad529be047850e94db079411d49e39e3e3cc47a4858706ba0a1413389b10b0a0d847a148e79ada35d42a689e290af12b413489d287473d0c1d147179ada0f4448489310f050b461168b0f05c20b422cdc6030e2d005600a885687af08641eb429791ce0a5a2ccc5990b3524de473859a850b0d4c142425b86a6096a2d1c9370b45277649b8e96929724dc74a40b38166252a474cdbd11d124e66a98938853b085c14e44bd91c20df425e492b93ba2c4242dc8e310b50be646f82f891ef24ac58a484391ee2c520c9c47d03251fde00f801b0fed1e1604c809b0f091e2604a8788841f083c421469393a21a4a175c2eb16111e6e425879a8ee71dcc5864a058e2a274435685f884b3059412c49c3940a24ba283c507125d15562d385b71385124e2aa849293873a447558ebf0ada270a535c36f11e1263e4c7874094d31ab43e84a6780ee150a532c36f07ce1912390c7211e7d1f4658785d90fa1297604780870a1d296e26a84e894b30b2c0964a57811e04a2239c07b08e518ee2eb863a94a70314039c08900e51e0e3c18492938b271479e4a4f947a3cfa525cda10aa511a679e8f3f14863cfc1e9887f147a11a2502ca050a0d21f674e8ea48a930d4443e42618a920982524c5e7145525e675f89788f5f0b4c17187ae947305f45114033806625ca32ac5bf0ca928de207854c8aab154420685548d63161c2c286b094671fc478e8f351e623d1c7a18a2f8b0e0e8a514ca1d0e5d253e735894e940b28146d049f39d7627ca267ccc3028e33021d1c35d0b0a0d4c26782850746099a513ce91130a12aa144c289095501be037842a8297203445e8876829305240a54a1981761a1c0e74a058982360a24dcf3d1e7e0f4c23184610935151e15c85469037118421847038fa63cd212ac05104a91a4e38186928d87397c730881b0d8527ce06787f08f93291c3e4479f8f3e253a4f5ce5313a50b3e16786b90551278e497840d1b4127860ec81cc93bf36ec47449dd8e021efc28f49db9aa224e24e9ce69129d271e6d089c69397088411181c893933a44752477793421dda4e3ce531b6e098471f49c592e63cfa4e1c8390c933aec3244979907225e24dfc40f1aed192640e8648937b103c2a749b58d56291c1fb49b1899e0e8a4d1ce411ca5266e75289999cd2253c748499185160014245492f9aee)))) (q (q (ReplayFast.packedGroup 6 0x179c515424f8f6e093a2e5c5710b950f161e28b14970f1efc5b14b85900a0eca538ca7116152e0e07488b897032c3c3ec85d902c52dfe5ea86468d6712fc35946dd8fb21b72547c6a9151d1bc63788b0a96fb3ac41d68eb28e472c5439188ce96f7014453181fe8aa71544206855296f32d2c759431993420c625bbc9d7104e1e125b1c5b505d52d66531847096932c2c3008a510d361d1a22fc7bd0e22091a003c45f000e1d0a4c3c1430d9e261c2034b3b89d6134c27f4b1b961e1c643e84abb82e20d8a08bcb0b0d96045a53ac2f3078929c62b48504849f1f5c12749e385c205cc3b4481b861a206a182c69b13810a060ba816d0392074c30081cb05e60c1213fc28104fd1dd65db850880972c340d6804b13c5042629c810904c913be1b785d284ff13043ba8b0f000609fc0e641f781761a1c0fb84ee932f20ac51141ef961a07bc59d81f08e8b1b3c3a284068a23079426242b7856e14424c9c4db000619324a9c48114c611c2489c30d089e10b2464c63905e1022603a80890a1d219e27584d315dd21560ba853890a72f1443b474f869e0b023a1c48d092a2c7a384c12b0881183e1fc83dd07a9172e46182f48aaf26cc2388a63144114663f682ca860f1ab418344f9861a0ec41cd44a38aae15bc08342459d223aac2d685b70b7e091425144a78de614621fec16b039d0f1627c8bbd09f90f0e40e816194e23af201ec03d16222c340d486e6807b23cc56d86150e86265458483fd02c20f0c2538b0d007a02c447983c516361a02253c85515b61854479874307fa26b404a8085012618342b9886705ea0d1a1e1cadb0c2a23cc3a1899507fa0584584882b135a074404184e70e1202c458684a706de0db41e182c105de2224429864f01221c34340815b1225129e42a8adb11e618543a189951612172c1fe84e70106058441589ad0e96183c04a808501262104083860d0ade2c34253874f16151c263cd8b0a894f02c459f82cb03b210e44a4446b86122bca1fec095010a1804585416190aa18540288adb11e61d0c4d6810710ce0bd41a341298d9a17f201ecadb11e618543a1899516122154586882b135a2c2c3cd86cd0bfa02c43a7803d14be230445c83fd0252024449f403d95b623cc30a8743132a2c242b980b101aa21542e5898d1326265c586882b135a074404a80850e121d3c59f808309ce04dc09c803d11e620ac4d6894911e620ac4d68adb139a29d40d3851d107e227c55d82f7094e2d44464403d82c22a145ad846b061a00f40e6416189ce2654584808309e22bbc10b8b0f02c2084416582c10c1d232612b893e906b17444a988e1119220d25a3c17502e609925a1c87f0e41270658586010a0914f629e811f10b926ce2488470871b29841c645bd936616f21c6c9c107190ece1d9887894b7296c58a455d9096157235ec40d0d7a2c3a5a0c5690f8618c258dc0911681109e0298b1b084d2cde1f18b36962702cc1028d1e95ff245c188839b08ae2d1a4a6c94d16152b0605e8ac08497004c12542cf85560b3a088c3fd137620ac193410b821604424e1c01316b10a1e14389c295fb024c5894aed850e2d0a02bc057161903c60788b0a82af055c5854ad995fa2c52569cad916211a6605386989593026456948ab8f8622aa533c9ad16c51d860e1876093c72bb4586499f8446267a4b5c9cf1691238e57f8b0c915322a4586428591ba0a1200ac00f002918ee471863a8b03278c2c048df91be25aa1e5c3cb162908b61bb822c8c9f07d4327450394aa140a141c283162123b64768ac88427084c533459b91c6166a200c3ef080119363268eb0882b025404d841516292dd600d8017080d0076010801d080d2dce58882250cc92dc62328052931f08e454a45cb91ba263a2d4c5a90b952dbe58a834106952db60678ebb1d7a12fc744856a96d7297c2954b698e222d6a5b3c18f039d2c760ec84da90a7272c23f8b1c804f07bc013885293570c3c2194957962a272c31544e5858a1f0c27240b592ae26ac05a4b658832073a455c2c511551be637c8484966f2c2c3de83ef07ce2c2408b85690efa2cdc4394b63937602c41ea486990d20bc4432811e955713dc555464d9d6620643264b618e1a2a9427f411796161a3c3a3411588722d74178411386aa2502088c1370226045c08a811116992d7e188868889bf0f9c03c839c87672e7443a433b89be0ecc19d4b5d8ba22502560c2b115812d6e26c836f07392d660638072804f07bc01381fe96af174442c4b5596aa2c52384cb1115b61c343f3870896ab2bbc5ea875096a71c345528500845b01e41164b1d963a2c3a5a8c9ad105623cc352448b89162c525a7cb0f0cfe1c0429a42459e8e3cd43f88839009f21f476040418a7a0b7c290808707de0e7201ec03d048a013c0208768969b00fc17d853f03992d2e4ad896316412d2640287c6857b2ae415e8908968f0eb458f4b45897e3a225a1c9c312fd2d064d6835a967f1fac0994b3d9d7a2072138c70d04e10116043839c807b00f402287689673297c5904b37823e0bc259ac051115d2cce35282f0945f00fc0e642f78fb60bda2c0cf291e3e3cc42c08f49145d16f642485bc96632b6c29d4b2f9aea1c6c6c8806a8d07024c34149c384ea163c69e89db1aee0a544e18260965b031c2394b2b962a13542744b298e4e0be2125cb0f08fe) (q (ReplayFast.packedGroup 6 0xcd4564406f80de199a1d7c0c901820d221c3c48502ca120421442f9890211f443c41619d1215b40b040af962202bc374418b939e0be40c586ba864b2e0c457429d961215a408f40bb961e1c043ec80ba851326ec1ba882b066a105a132c49108e1092e47e8b1483db136426241b993a6253c2ba856080d72424033cb7511762642032cb1511f62d5202bc013002225ea01bc0c50fd6143a018ca510cbd00be4268347067a2c341788a0d005e00dc426834705e20194017805703a621341a3833d05e228445068b0d05ea0d3c5e48031000615bc06f863d0902254c58581ab14a2019c1a6834f00d6268458480c5120624341e5837b15aa2162035c94911ca238456c40678d120c4440181cb085a10ec227846f04961c544478165085213ac26a8b1511c20f2a032c82b117100de58881a9006e2f245ac895300ce2c2a01bc2f1105622e2018c1cf101a0b8c293402f80ae00441a782c1006200bc0f68b2d161d00be0188217043e015c008884d068e0cf458682f105ea2c440178807035215c4554857314ee0a740e78b5912a62c241b18b9d032500c602b8011069e0b04426834705e22c3417a80510062015c008834f05822cb4586803703520a2201bc347109a0cf402b8011069e0b040dc8b0f0512119c58581ab070e2f2450f8d1f1e9e36b46c08e8903a60bc45088a0d1a6a2c4c00582f504d2392c71b80c50fa232b408c8ae3095e35ec2c98d8f126e01ac2d089df077e0eec72b8e6d12963a7475485ad006e114421d844f1326130c75f83df1e2a0a3424f81cb0e6e14346b6816500f6139c21483110d120fbc1d085f71292250429389710122073c3a28ec7133e000c20788391ef60a2c283854f0fe225fc48484ab1c7e2adc42b8f1d1d261ad201bcb0b0356119c008834f0582074c1a6884d08662b62018cb110352220c587802f0ae22aa40e78bc916b201ec01883e704c900c61b484390bb22502017cb0d162206a40088807069e0b04248884d068e0bd402882db120a0c94017803100aa0fac340806507720ffc1b48471006e199c1d78b4c8d6b15ac2b68b3c8bef10e400186e4893f2c2c47c8b9b0dfe1e1421481cf09be059406f80e716121f0c297443388660f7e1ef81cb066a17ca219c32d02ca14340e583350f0a2e6c218438785e220ac45c4289909a0d1c17882f50512073c06f8057070e00441a782c1067a21344a9887310ea0fbc1888242870f20ac45c428980ae00441a782c1109a0d1c19e82f1141a028441085f716b2254c1448011069e0b04426831109ce090c26f826485130ecc2938b09087201e43a5426587de064c58441b980ae21341a382f105ea15bc0e785f716160cf41a38b0f109a0bd452f8a61143e208406280a901aa15bc069809500220d3c16081d3141a01441a6895700f6139c50d84390a4e0c4412184df07de0ee45848391087a1f0c0dc84cd0c9e2de2121c07b0865015e4268347067a0bc4586849105ea01441a685cf15961dcc0fa805701a615bc06a80a9039e17dc47182db12a62c3c588863d10e621d458583ef06222e8c0f684cd0e2210ca02bcb0d0b9e05bc1a68acb00ae085c48c4057868e1dd45e4833d05e221345068057161a0d345658b0b12a60bb40e7852705ea01442e78a1f0ee607545088243068e0bc442682f500a21dcc1708b0c848707d41328ba5039624ec29641ed842e1c6410f406785e21ad446681cf17860b8c29340578eea21341a3833d161a0d345658b0b05e20bd44a9831100ae21b42b480df04862c240e783e71746176a02bc347109a0bc417a80510b9e1dcc5d3884d068e2c3417882f500a2173c3b98bab067a21341a38b0d069a2b2c3ba895305e221cc1f7863d1d120c4469a8d1f040a34f45858b5908f6124417a80510b9e05bc0f680671e9e2f2450f80570ee607545088b13001609a47258e371086175c0e5880506c6061c78a80030ae2039c37188bb195a36b44ed88e305ce04646bd8d81095e164c6c7840f126e01ac49785a113be25fc1df83bb1c7e394c24f89d312963a44755804f0b5a0a345cd8b9f06de0f2474e89491d8e3a9457f8839070e1fc47588ebb0511210e0fa81d505de09941ba884297570b845874ba78dc62c425d2c1f5161e175c1324ba386e6063a5cfcb0b073a00d4388846f0a1205942154b9b89d6134c1e54775909a0d1c178882b1171142e3ba850a96f31c644a082650faa2d2a50dc3a1073e0fbc18888769423286c50b88b8941b284450688b8958f2c3c2118ac706612cb61a68b2d0b9d0a267bd88cf1d8e0a22537c2f316291d9e5858095010a29442af89c084fb1d9c13e8b0e9077089453744e9962a238441d437d86fa23842744ac185b62b0258ecb2f13bd19161f7864496032c3c29c87db16012c1658e864c8fc72de4758459f90561f8a138c9cd04e116762ce859f0aea395a3b0cda5160a363a32bc275095d171e2ec89b90cad108e46088bf0ec2108c2e3496f869a0d3c4e546e185e225bc37047ad961a05cc3d64b9993be08746d641a7837606740d38b2091ef2734467446b88d6176a25bc8fd096e23da5cbc15f02fa0fda451c8a313da0eca205c84908152e562988b4a9727363c6d24b91899e26424f5ce4b04d227aa5c7c7d51641213e300884e8e8b22ec3a246318b7618c25c6c483170d13fe38c84fe971713ac041839c9713) (ReplayFast.packedGroup 6 0x2c2430186070c1217fc0048a8114fe036c3d38dad0f260cf471b884d1e9e0d1c1798cad1d8e2ebc64b80cf03362cb2067cb0f1b021a1c31c80cf01b6134c12481cb16ee0c0c21d86170989033e0dd82711c9609a413a858f0166002c2608595126e168474483bf1e523c5474e86ff0942073c0018ae31af6363c6d289df0776395c736894b1d5216b42db8d351616347c45d8ab915da390455b88571d2615ac0b0804f019e20743f88f1d1e6a1b5479885c50b0e0d7412d89b1155e1612138c1cb15ea2c2a124c2f315ea2c2a0ddc02b1612181c30188ed03960bcc57a8b0a8337187c0ad80f182a22c3206dc34d069e21344b581cb06de075434981c9161e023c30f80f0801300ac584834d069e181c06080db06de0024138833503aa1a4c0e48b0f011e187c078400980562c24303884d01b60dbc301800906220f7c0e581d5165a2c3c5028b0a801300ac5848607109a036c26c861706de0cf430182f30182066c36d8b0f0e3200240dd802b1612181c19a8a05161506ee4b587cb03962a5c54e888f0d5a2b1c4fd89f70765066e426819b09b2185c1b7834d069e0cf417981bb150e0cd40ea8a8f03922cb40f5807b0bc22c3c04883ef111e1ab41b581650a6e27a4124876b0dc106ee426833d069a0d3c4b581cb06a207543d581c9165a07ac5878091153a27541b586ad13ce27b412885370766298421140f180f6143a06dc34d069e03041b780db0e322c3c239832081b70dbc1a6834f018211ac30b802b1612181c30180db066a0bcc54a8baf01820dbc236833d109a0bcc0e588df066a2ddc269882b161615a40bc85cf02b61eec215848108ce10ec538817112321cc412c81750afa0c8c4738abd148620fc0dd80f103a221ca235cb0f08e60c865798b0c86072354418400994c21f6c4db80088603297c51e864684570cbc3a641d1910a0ca20bcc33d109a237c1b784d303d601ec2f08091073e0fbc4a2896502f212040788aba82f310c4026843b136a17da06dc02b16120d341a783470c0e180c06081d50392036c1a6834f03aa07241b7847281b72c3c06d82f315ea2c2a06dc0db0c2e2c1a06dc34d069e07540e4809b06de134c19e884d10560bcc30b8b2d138607ac03d8b0f01b6223c3568165064214dc12487d50fb61db43b582f103a20dbc19e884d080226a40bc41d1805e22e41b58a5f0f921e1c5858b5f085505e65858569068a21cc52a8b2081f30cc45908a5f117103de30f86da81bb0eec2ce83bf0b4a395c736854681b7024417981cb06a20754354850d039205dc04785368173242c18885da80a722e417a8a6316b201441138b4c80572c2c180882b01b603040bc8a5f14c22c342a4805311fa23cc47c80f90cb2238406e83350c02074405c80d307ce173c53381a5116e2d6401588c30c3605c421c80830e9500ae4a080f70f7a2da420e802a81ef05c417885d108d62c3a029c0db161605e4586854914c2297c180882b00a626ec4a4893f01ee186c11588ed0a0607e40e58601060602e4242422b9056014c4dd8301127e03dc1f3836f045602e40e58b770bb508ae1b783e709a62c2c0bc8a5f14c220ac02989bb1292186c1808a63067a24fc07b872701221a9406d8b0d0a920304321817102ba0de41c087990d9a1e3429c83db0b9e08ac27b84c48c870bc4439887512ee191418885cf05ea1f7c01a81a500a2190c1d883ad076a2d641138b4c8c371f143dc81f916960f9c1b7871106d1014e42680530c2229aa029c0db02f22c3430d85cf14c6030435a89d70d762ddc4b584d307ce0dbc53583a50f62167c1d8809102620b2c0aa805308551ad618087ef14d5186e0d285ce8a93254c1a68aca82f30c0441580c10a920d1c0bc8561137625f45354561927e046c07b872682f3036c58681790d562c3c30d4179814e028c06d8b0d1056158424086b50f1a1dec2e786e302f22b3c51146e381d62b3c51146b581b62c3441586b5159e173a35ac25114462a14316861b8422173a2b0c0c110560c042a480db109a0f9c1b78a67161a20ac49f80f7069a0d1c56588af02360994069832305e6259a2a4c8fd11e6196406e833501a60f9c53388ae8a0f28ac0b582508603075406d85ce82370c9408d412d825a26ec59f42ff957e1e0a173c17b0a5d066e47088090a91036e42680db135a066a15fc5971325066e41580db11e6003400882bf018224fc048854481b7003400882bf0182036c048854481b708b4587800d00220afc1f380c114ca299c415807903a60c044a082ff01b608b40068011057e0f9c0608a6514ce0bfc4158941161e1c6403c81d30d5a0c7429b878d0ef61f6c0a68afd02ee0bc401782f511720dac52f819b039e1d2c06f80e716f20b9c24240db8396036c05c80d305ea230c28386ab087213641d04507961e1c6418e85370ef60534178817702f614ba261c1d305e620ac0e5833511be1e1426f44af8faa2d3a015c08309b2185c01544ab87ca0f5224fc3ef12ee0f52207c40f08462c9a228c2f110a61b82219c48111aa0d5a1fac2f10d110b565ac82d4854f0a9c1fa8f4485cf295458542d5945a28842298430844f0b541738666819715b4422408b8d9e22ec34e407580ea022c1b88227019510b61db839a882f1f34298440f85e2108c30d4167962a23841e5415382a6059c28a429f962206a414f43df8136))) (q (ReplayFast.packedGroup 6 0x17942bc8091104e2524269836f0bbe2dcc0038b77108e275c29682e114c6297c5308b0b077200d41d2839d16d20ec44b18087017208b456581c902da009c13940b996120bac2b485250f0e217c3388255116d023619e84d306de00042ef86db01fa2c345b9800705c2209c0468b0b01720fbc1f38b0909ca15a40dd852514ba152205ccb0b13ae211c5bb88270a5a23b41ce83d5010e2cc43d883170172141a046c33d06de1eec26984c509ea1b6c2638b77161a03f4170884713ae209c323825102d61db408d83d5095629ac20083dd161207441708459163e02344b98047028a04b20e8c4311616120427281d083772c2c1f38b090ad213941f78847012a02643358b0b07de0f9c58484e50ad20de40dd466b87b605740dd45158d56291c51640fd867a1f340648b11000e02c45848b0d0002031c0d287bb13ae209c04a809911da0dbc269821102b62b3c110851502ea28841fd8a5f14c2254c1de8b0b0f8615a41bc866b161215a43e188470e3229fc53c81870ef20bb41d98363084603f429b810305d519ae3c28b5b008210ac01a808714861f24292866b0f0d1f365868001018e084458747c5932a141a3ddc09901361c9c2c147b99d5216b42db44ad9c8212b219ccb1103520ce23d7c1e5069d10fe3ed892a84572c44003843e82c3217c11540cb89a61442061c0cb02c101ce061821b00e5160e40285828f5706bc586479981ea1c3c5448d8b1a3e09d23a8cb1511f21d42330ca8b137909de13b86608f1329ec32c85758aea394a3c1c91f1d111e0671f88391ca61fc44e98a268dcb1b94585477b8a6a2b9c299410d82ca1a6c269810c82432c2c5288a7081fb03f40908532825f04bc49c8d350cad1dd669a8a8a8edb26b408d46f98ace1be23b5c909080e26f23a5ca3711d6186c20687048e830f9c2ed470f9a3e04621e2c33507890c1668f854e8407073410180dc816f176c27383090e1e056c05b41e79616294418241998efa1f0c0f34195832a066443a437786ee1c2238ec58f0e351c56294896112ba073a384c4f7042a07b2182c55f0609167e47a859e8e0b36044de4513946a1bb428945f38e4e17ca372c569132a21ca371cb0f1b061034370cd8b15111afe59481ca8d7727e450083568233046449c8d3515151ad668f8a8a8d5309d468f432f8b220cba1b5c54d0b1e164c17f836a8d0715342c785930e360daa029c17b00a51966737894a8c8b39bc4ee46439cda27722cec7811cb10eee1dd859c8c770eec72c461f9b4623a230dcda312fd182e5898d788bef2c4c6bd400b9626002a059c0b31af1163e0598d7a8a9b02cc00544a5894a15322a7c4a50a9d09d62528d76825f09d4097455384ea163a08cc119025d0a1e143855289c706bc27145e18eae1eba2e2c00d1075161653a8b14893f1c74341447d893e2c42095c99d025510ce23e843282a706940a940578462015a2a3c8f71629148e4f18b0c88bf0b1422f451796c22c52286caa31715142e5c38b0888d71c7457e40f1818a03c21efc09507bd068e4e88a8e802b068c00a43078e0a18ea14bc2b10192182a124cdad04ea163c0598ae304920a5c4ef846b060d141e4248740893f181c3e74473939a122a182cb0b0f7a0c12235cd35195a03d449643d191f6205a197c593065d0dae4ef8296865f2c7414b43218232163a183cd7b1aee0ba2181cb0f1b0610345c942ff961e36042608b9284e31c0404b86cb0d1e2bf2124c00b1af6164a11fc50b16150686415894883370f4417f41799c96394c3cf412b917e19b428b40f186e211ca06ec8a11615014e58c812b10b900ae53184910645001e58680c100562c242ff83470012181c06e83350f32180c17987a1152a13ac0e586bb06de0cf43938b7710561e241ef805301e22ebc0d78179000e20ac584895303a22c2a003c64700562c243018607068e037419a80090f320bcc3d08a9501e2030430481cb0d760dbc19e872716ee20ac3c485ff09d60f7c02981af175e05e40cd8a0b034215844dd89b7135212ac1ea83dd161606bc5848569068a06ec2408a55086211c40038b208457218443181ba83a315a40ddc87311860bc41978943020603f4291419b89d620ac17988e705aa0c8c2408b0b0ad221cc46181d082f313ac415817902d6191c4a98b0b0ad205720bcc8e705aa120446a837881e300243cc802b1612180c30382f30f42037419a8a9509d6072c3c68347175e17fc060836f067a23b43938b7707be014c4158b0901e22c340d789b3090203dc5858b0f0ad21aac43982f1118608aa078cb0d161206bc4d98481161615a443988c301ee14e41f4870880a720ac4d38401093e217c1d28035127e25241fc83b50762024458681af00a5037600486cb1615036e008899e819f141c08d404382d6191a004c36f0c2e03c40158b090c12180c3038347067a0dbc0678617109a002453f882b018217fc540879301b6072c3c486bf05e6237c7448b770dfe136471b87a71b5a325c13a858f0166002c6b68d790b2624dc1348f4f1c9632b47638baf1d3a010c42686ff0c2e20ac23981eb01220d0c2b281788087173c0ad87bb0856119c68f843b136a145411f819b094205d40218b2f1aea3604252810907ee264c4ef80dc81e32c3c596815b01e1037656180dc81b70d341a781d503922cb44cf8b0f01220c1a067c0c10056) (q (ReplayFast.packedGroup 6 0x7d4028899d00de031c3b981a501de2c3c415839f08b2067c38881ce80df07d402883d508020ffc1fc870710ea0c4421481bb08ce1194037820705f503b61c8835910e6221c08d407589a60dbc2b481f50f7e19cc0ed851d107a0d341a781e5055203b43df89a5133a07d40c08403069a0dbc45485ed0b9e08b42e28075011e021c25a813288072c3c3ed86d681db21c40e4831101da0e721bccb0b0d2a05741bc85090de2100c17d8a63132d1ce608189468e230d543a6470791022cca306c37f0c191b5e41580f915361d6c38a8419036a2d740e744b585d6051c19f84b48d8318240cccadb033119ce06080c90a3919c613982751b1517962f284da846b13cc1ff823485131ecc144466f9d620ed4759466b8d9e128228bc0e701be145c19c44d79c7e135a334c9bf130e09d232ccf29046d18c607380df090917e64df8a368bd71cfc49f45e58dde1f8a2efc6a514910ce607083388af3039c06f85088aab194c65645178e5a14ba28acaa50f4513967948e891c96394c4e982450aaa3cf479f8713148e29142508ab888d33aa475f88390fe219541e984690a15135e2ce878889871a5406e4499822e072a07ec9a101f9117e3b985ce88b310641cf43b99e7a3cfc52783b914861e1a220cb15078a0f44179441385e6135a122ce890489103e0738b0b0c0212621fdc17103910ee639083d30b6a19b45a0412182422c2a1cfca2b00a2298c4528ae71449048634d8120872b038406f80fc867f19bc285433981be0b7a199cb15139a145a18bc9d10bf10a964db89a9169d0a864238582833323cc3e24093812602540cc429f90fe0f4c3398720851329ec39c865884e7103447540c38186207212bc4f309da2c7a115c6c1062507463ea822d161d016e041805a83770e943ef839f1612021c4d387bf0a4905860a1840682a30bfc6b68b2e828b38fc31d40fd8f7e18c2067c7d11636085c48a40b989022c8a022c09101b5003e01387bb161a209c4238b0b008a1b5c05c8b0d001e06a44238027104e011436b80cf05ae05b45bd89b905e9033e0078b0d0352211c0138827008a1b5c4a9833d161e033c587800f161a0dbc26980010352211c0138827008a1b5c3d78953067a2c2c00380c908be1f6407e83e7028a0c441ef414591da176a07ecb0f0e32211c584856907660fa41888256819f033c0008b0d001e1ebc14f40cf96120ecc0c380b68173033c00085cf09a60dbc423809501360ce426180b8819f2c3c008c82711f202da007cb0d0f76211c0138827008a1b5c58584d306de275c0008b11000e033c008800f0a920f7c188880101fa211c47683df06220dbc1f385da81fb2c242b487c30082120c4e5815d06f2289436d8b1a81df003c2ef8150819f2c44269836f108e025404d85cf098602e6003833d108e275c4138b09017214b41d98a7f150e178c4a940b996121f0c2b4800d000e23b4269836f108e275c00083111002010424189cb098a02e41f78242817321cc2408953085210c43d5816508762e5c06e404596160dbc0138b0d0002011405c88bd1186134c1b7884713ae209c0d480cf105e08a447c89b907be1a944308863039e1a545cb823f054a1422067c8bd118600045878707091e28640fa87d9175214dc0ba821d126a0a8205ccb110172272c1a740b98e1a22f446180b909a622f4461884713ae209c36d88f913720f7c352886110c6073c34a8b97047d02e605c8b0e808b2c2c0138b0d012a026c19a8044819b2e3458440b98fb22862022c045161e209c05bc9b90db1023648c85ce808b23b41b784d3011a08740d48847104e0004417821105ae17ac0668339161223e41ef8569067a2ddc42f8861067e06ec022408d917a230c476836f108e275c413809501362c440468709042223e44dc83df0d4a0dd44308863039e024405c836f0f861c4458483e7016e15142e740b982ba0de4512408d96220e34476836f108e275c4138b0f04561c643ec8a7f15a2103c2968b7710be1d041ca40279616023419e8b0d0f7603f40678b77108e209c4eb852d11da134c1b78001004e06a456587ab035a2c4426f8007161215a43e180ef02e21204218843b139611b2013cb0d011a0cf407e8027019e2ddc423882713ae14b4269836f000202e4006800f0b9d02e605c8273000e2c2459185690666120407b82570d560e042998091159e272c54f408d869e0cf458687bb01fa009c0678b77108e209c4eb852d11da134c1b780010172001c0468acb0f56137c5858b090ad21f0c0778171136a23fa046c2731612000458680fd0172001c19e80cf16ee211c41389d70a5a134c1b7808d09022c2c2b487c303a2095c47680cf16ee0dbc1f385da811b000458680fd0172001c19e87bb004e033c5bb8847104e275c29684d306de10c45ac8515011a046c3b689bb080229ac0b088b5028a2c2a077cb09161615a4020884704ae12044358429053a059422080ef01b909ce0678b7711da0dbc1f385da84af15a40208569108e209c04a809b03920fbc4ca840110be0f5445b828901c20d8a0e8c09501320de40ae83fa83930a742094145908e15a414e804101c21102067c09501360cd205ccb1103ca19a2046c3331615009e47c834f00022c3c269836f108e275c41385df0db602344dd80cf0132025404d8b0f011a0a240008b0d01fa23b44dd837504ae) (ReplayFast.packedGroup 6 0x1bf445489df0b4215041058901077e070424d8a7b0b4a3aa42db8ebf10721fc432a8f290626075c01740fd801201a43c986030c0e2c5408b83350b09023e4e9864480eb2c5458587bf02422a943c780d50d960cd4278406980122c2c034878f01aa1b2c58a8335069a0d3c2208585161e074c57940698f7e048478a8009162a2c2c0348075109a023c1e8827101fa0384073856f01ba0bcc0e583350a020f7c396886b168103f63ed87d5161629545268009162a20ac02880fd11fa0f041e3864f05de250c4d482390cfe05f459040fd961629543ed87d5149a0d1c004884d067a38dc41585551a3e07d402880fd1a6a002c2aa870f0bee2c2c68f8a8b068e002458a884d0f7e1b04526833d0fb629543ea834d035206946d680c7026a1b5c0898f29005e0d5409540fd81fa0ee458a86c10f7e26ec09a88f1077a18a4744814881fb254c044408f961e023c1b68371069e2bca047c08f0ade002458a8b0b0f7e039c06e868f066a15a407080fd161e0d341a7810315e505f60da8714826b26ec4d4840111e208e433f8b21053a2d9438a411394aa0ee452687e3098238dc58a8f4f10561b047638f7b1c9615a41348e9d01121b5c445899d10ee044c18888e11d1208dc3348741192d040e58580e701ba1a3c2b78b1503a60bcc0e583cb17362ddc26f8516811f2c3c1a6834f011e0dc4579408f8f7e048478a80690902002403a884d16160d1c58a86c1067a38dc1a682691c9634d4005855506421c3c2fb85930e3a16642d08b0f1e9e20ac7bd8d1f151607d4028865302063ca43b980b90a46173c0638a57011e26ec29f802f03ae11bc489832d02ca080a081c4db06421c7452a8ec71c963a740818b0f034a2cb2081c953011226ec0e088f1192e18a43348e890dc60efc48085a514f616dc23440899172198c43285b5168204d4081894080eb2c2c52a8b151e9e1efc0908f150d823b1c7bd83471c9634d42aa8d1f151615a41348e9d00161c3c2fb859300a2027c05186a30d2a1b3c1e9852f137e0604378817d02be05ec17482531d120cf403a8e370352076c2cc8dad037e16844ef85e5077e240411b85a514f63ca42db8ea90a463afc405878080d32c2c0048b1510561efc0908f15068e155468f856903ea014408b8631090a05c40c0833d1c6e01a43ed83d10e4e01840448e8900de04341dc86d71376229c0a488fd06e2117c1e3864f128606540e783550df6067c15a876880d301a41b8836d161e0d3c57941499376130426d8b151e9e1b047638f7b1c9634d454582691d3a1c3c2fb800b107a299c1ea8dad192e0314334845f0cb104363df8ad115421de2037c99d117e21ca034c009162a1b0476387bf02423c5474e8631161615a40b884db04d20d1c725800b0aaa0c8438785f70b261c7419e8e370b32168442680891d120efc2d285b7069a014424281f5161e22a40c0874702ca3d3c7bd865300de06fc3cb8ad11b5a0ee44ef890114f63aa475f88390fe2195479487730616173c063846714ae023c19689bb0266113c03440898c7a2384443870680df0d3c1a686730a3a17b411285cf0112023c03885c507d6021c25a4061934e0f9c0e440098012245430b403596161efc028809d000603a417685790eee21cc18881650d36269c0dd8035085610a40308465145d01a6165833f005d0026034878d001101a65858347001e01a430081d307a2173c1088b0e80d32c2c1a68347001e1efc03480e70ade03740b2868f0396074c1e885cf01de2c3a034c0510f7e07d45858569109a01bc1a38a5109020d34022833d09a6295452686c100d206fc53f8a7d06560d640378481161629441a68acb034a1efc2b48347109a1b040348a7f14e606fc0288045067a134c52a8a4d018e0d9c0b28429062205241b78401134e07d43df882b0342043409684390f0e115437b81d105d505260a4870710ed0d9e3df8b0b0ad20d1c42686c100de01a453f8a73037e0d34022833d149a0dbc297818106ce1004086878686cf0524089435992a602e43238251103605d45078769023626a41ac80c70bde0d9c0c0820b083212721b3c0dd02ca0cb40778a43171e2c3a1acc11b06de03b40a4432b8ca2192c1ad414980a226ec4438a6b0c9e21dc29283671289044e415870703421a941958876821b20ac0d08329036e1c52034c05103ea2c2c240834d008a0d3c19e84d314aa29341b7867303b614744a984710a22079424a848d055220ac07680690fba1f5c328864b022624ca034cb0b14a2134c52a8a4d090204340b2842900d20c4443b886907c21a82086cb0b0a5e060408689bb038226a453584ab07562c8429081df0291043633185b9053903b643284011171011658586950a5e05f40af817b00ea06940ed8acb14fa2e5c1bb8533018e011203ac953017220ac511406f868e045c037800f0ef901be426834716161efc037800f00ea18042bc81d307a205945878ae90b9d01d602887bf03ea2c2c2b487ab06f2045c06a8335068e0cf4007860103a60f441bf85a908be095417881cf0af621d4254818f0a36229c1c4406f909a2c2c2b487bf0c621d1c0b8810d00de2684171863d0eee238407e8359110e1ce2037cb0b0ad2213408b83470f7e0484007860d02e22cdc2698747021a0594242863106de014403a81bf15a229fc53e80ed0d820d340c08b0b0ad2))))) (q (q (q (ReplayFast.packedGroup 6 0xb43018069161e0f4448a8347067a38dc78a8009005a1c2c3018f4f1c9617c46c08b0f0982002c2ca85d70e5e05d429a875b0eaa1a1c31c82f107a23df43028ec7105609a42d781d31d121efc5858d1f109a081404480cd023204bc6568c9703ee29ac0938b7a819b136c74e858f0ec216645cc85a112020efc53d85a51d5216dc0cc408986de038419c8b410162173c4d2899d080208bc07c88b9037a147a034c02d03a60d342e7815b01dd00d658a8aa511f627341e5402d805a00d458a8aa5139a0f2c47c8b48808b27a44f883b2806b00b40048035068e0cf40228069068e003c5a4406992d218e4178806914a22c2a034cb49109a2e12022c035008a25a43434045801e2d2201ac2170e1a087a016c02d042e1c3448a4033814a0332016c009008a00d40168b0f162a18e4343860705e61efc5858569011209c4393877d066a140437f81cf01ce1cc4297402d806a011458a860705e62c2c01681a5035a0b04596402d81121efc30382f3161615a4034833d161615a42ff82e10c0e03041a3882b0f7e01440168b0b0ad220ac3df88a712a62dec08b8631069a0d3c14083350d4a0d8a016c2510c8e010c07885cf03aa1df419a87850ac22e6c09689bb106200b401940898f421054300406996162e5c46b405d937e2a32027c67f0a7100d601a8d81161e130468f82050a9a16540048347008a2c5458582710e4e18e43438f7b04d2392c7a78f15032a3b1c74e8e891e521efc19e8e37009e2c3c58a8b0b04e21c9c2b480090d0e18e417885f110561efc02880c902061ed45688ad700ba2c3c58582710e4e15a434387bf14c6297c453895300de18c424286d70cfe21544a8405d926622e44dd82db0d02024439782a500861bec02e404f9b5a133449b80d50c0234d42d082f3066a1bfc00883bf039e32b400188bb0e1e2a2c2c789bf05fe202c4ef8e3f09ae394c75489d30b5a3a4412285b7009e3a9479e8f3f1072118c408864880bb2934242404380a205d43b44035801217c40228b151ef60d1c41581951d8e1efc0288b0b109a00d40ca8b15109a2c2c2b480090be21efc03481030f7e00243da8ad715a20b5c0648b0b0ad217c41a3882b00a20cf402182d701922c2c2b48a6305fa254c5ac84d100c201bc242834f05820f541038b0b090a11240ef83f907fe199a021c04306da0dc41b9811b13762e844d483cd05b20d3c2e78091044a05b42ee81b1128a0594072852f067e039c0e7895d15f1010e3df80090f6a2b5c56880c9161615a42f883470086120452680ed069a11c41a7848d092a08940a4805d013a047c07e808880bb01441788933117226ec41e88f1079a0f741f2852100ba060458f40438e8e05942f68b2c806b36b4266851f01aa18045688ad705e60f7c47c87850dfe2e6c2808035161615a434a8b970a12120441582d512a6010a01ac2e1022600241708a9b173634d468f82050a9a2c2c2b4882b04d2392c7a78f151d3a3a2479487bf00a20cf471b81871056014453188a712a61344352834f039e0b0401a418784a2191c08d8175174226a40ff8cad089209bc08c8a8b0b1e26fc23284310852013440d830102ca264c13f8b210a1208dc43f841710d61cac5a0418183be1152081cb1501aa1e9430082f3082901a616b805106f2254c5858695105601a406e80d50f4a040a034c15f147101160228007122a185a022c33d00120d1c7a781950f7e17c40348009068e1efc4b4800f008a1804585404586921ed453e80090be2060416b834712d22134007882b032a1efc0288b0b0ad2180423c8a7f069a0d3c0c3804506f1061e0cf857317420a045bd811a80d31a1c31c818f1b5a133469a82f1161e134c1b7882b04d23b1c5858d1f109a15a4300800f1efa24540cb82f110561efc5308a5f114e254c03483b310e60d8c03781bb030e269407080e70cfe2e544a44197926622e465689bb023217dc17f8b99032e29ac64b4197951604647448e4b1c6e2c3c2608d810016165449b85a1077e3c547948669101638fc26b8e5313a609141e988b111762064272418f80122c3c3438639019200241a382f10be20cf41b78b0b0ad221340da882b001e09c431381cb14fe29f42b781cf032e229c4a9818f0765065e323811b032e100443b41b5922a08c411785ce833f0dbc114846d09ea131c0c082d7019220ac028812d01ca017419f82f1033e11b427a84d3114e254c5ac847500d22bec1d681ba833f094408d8175137620f40ff84ab07ba0fc20cccf2909b60f4c4bc4195832a1c343808969161d065630480090f7e06644158849135a0cf42718969068e18e434382f11172254c3724181845205220bec2751a3d0566190871d1a3e09d4371414985ae0324154400980121c3410b8914826b362c139412b81e22bca090cb1505e609c41e241138ed20bec0ba802a82072c542c2832302b20cd207ec3e714cd010607080e90aca0c9403489bb11e2010203ace8914f501a6188830f0765002658587bf00122c5403486070c061e4c3c6807501ce037434783350b0901d6004807500d21e546d685ff0f1a1e4c3018607162a1b041a38e4b0aaa2c2c2b482691d3a0c8438787bf00a209542bb857f05361f9407e8b0b1e9e29342408f151d8e3dec58a81f50b0a0bcc58b833516763a2419e868f159a09c471b852f09b62c3c38e86830302) (q (ReplayFast.packedGroup 6 0xbc44b686310d6d04464dd89ad14d5043e26d86ed0bc9041e71b818080b726e445b404180b6010458a870d0dbd0106020821105c9016e585869b0f7a1d9c020810700b6061c1f38041045a0dbc4268a671056125c08781a50b9d043e1b783e708e2020c20d4107962a065403488fd03aa2cb207dc2f516f622e202dcb0b0f7a1a6c08384bb022204941b8876706e60db458a808300b60f9c426834f0b9e160c0ea81cb1616294434d87bd008205cc24882e1016211fc2f4823d048209b416380fb096e024428287ad0f42043c31780fe824b0f9c08880830415044602081ad034a0b04596410780820dbc384405b80b62c5458587bd0d361d9c138806880b7016c0c3834707ce0dbc4268a671056125c020822d16161ef434d8a050ece052447885cf069e0d344718125004e255a02dc36f0e1201064158041156a016c587870116161ef434d8a05031629442c6876703960b242eb85b30e6a1d6c2f088c70ace26dc4d488d881c71b243e04041868e0f9c02d8b0f06660dbc533804110561c0458587bd0d3628143b3832714a21454530884d05ea041c45f848f05a606b40d781db0faa1414088873512ae000407141079056299c1938a630106106c238405b868e2c3c380805b0dbe01044158b0f0e021b7c1f3836f109a299c0c588b7118e2d5c46182d3062a1e3c3c981a303962104083405b961e1c041f383471056016c0c382b7161e0f9c1a3805b030e20ac380836f109a299c1a7834d116e22fc16987d512ae27345688a7f0bd60e6215bcb15032a273456b8ad111fa213453388b7064e230c45f82d3056e1f541fb86ab0dad0b4e34388c882232ab455880f880b70f9c587870100b62c540ca88fd14ce02ec587805b162a065447c88fb0f1e1a4c03481e681771a1c31c802e80b702ec1f3834701622c3c380836f14d601044268a6702220d3c1a682f5143e123c29b809100b6272c2a284250bf6173a05dcb0f16161ef434d87670291010602080ba809f2c3c380804e85a338fc166c9eb1d210ade5188a0b158d0ad658585670c7d0aa611381fe853f2c2c2b38624853703d46568ab90b7236b214bcb0f02e60b420f8c7c103e2298c59a42938bae24fa0a3c047028e0faa140c4af161d09fe2b8865b0b8d09565878d8109821b82129c9a9116d09465a1866d053d093e23b848d08e1010e29586fb0085091623d84e107e60ada11bca8909821b8a118c4810e8d08be188842a84531b342ad4225859a2bda0c3c02d030d082e20d8264840f38dc72582690d4d080e016886e8283050415741f3993207ca0fdc0f5195a0c120fbca4d0a55060671f89ea828324240a0417d8fb60cc209ac18102fa04d20efcad7087d0746355851282db1b3c45d816c80672c242ff80a30065070632185750c8906fe66186751981064e72587b3032505ae45a8a2b144205ac43441bd9c82394c3cf41bb832e158a0dac713120e16020cfc70d049d06666cc827d1b2d065e04e809f0d85061e05d8b15032e23f40c38088832f02ec0cacb15139a2d4a0c9c26914f5063e2398b14830f2c3c05d8b15154a2c2c4e6848b140a23ec47c81e700d1060668f812e82db225420340bb8176185a0a4c9ad0291015e117829303520b6c02b85ce8293281441587fd127e175c2fa41418e2615aa07ecb0f0e0217443ac877a817703f458480bb02822c2c3de8a510d3615e43b38a6310560f9c1b78a670f7a18ac00389cd0bbe0a5c19a8a7f0889050605d8b0900a208b447185ce81770dbc58480bb068e2c3c1f38a6716161ef434d8a050ece2454013c0270cf60dd205dcb0f0e0215c43ec8a19101e2c2c05d85e714a21a6c48a8aa5139a280a09fc5d70b3d049e3db87d50eaa14c2089cc99025e2c2407a8275101616e46d6410396562b3c1bd85ce81fb03f4584836f16161ef4528869b068e15e43b381130f7a0f9c1b78ab514ce087c00784bd0c6a1a6408185b30d7e180424f41138e122c3a081cab509b218ac1be85c90c6a16cc34c40fd96120dbc1f3846d09a6087c58584f70f7a1a6c0418b0f0ece0d1c20d839d001e26cc18487ab1596074c34981ca81db17ec2e740e589261c4a06ac09f014e0b4a066cb0b1a3e1b3c3304041805a00241b780e5161e1c04343863900820304003833d019a100401740cd85e20dbc1cb8b0b087615a442688730d121144240831111b501060728009161e1c0431c8687005a033424885f108e20d1c240884d005e20ac17883b3174226dc4d688a709021c041b787bf09a6010458581cf1002064c4d2840102821e2c06a860104aa0f441ec8ae115b90396016836f09a603da066c5f103f500b606686030c0e00b40728b150e1a0bcc46840e5961600240728b0f0e021a1c01680cd0c720bc419e860313421efc2b4884d10ee1a74401877d0d1e103a072c0cd000e25a2066c0cd161e1c0401689a1072a0024343863913420cf4426869d1615033601680cd174226842dd89310c662d0458540cd9616014401689a1019a02c42dd8b41027e0f341e789bb012224c2066c629161502261088b2c80d32c544e6833516a500d60dc8e90805b00b4066803500d22c3c004802d0e16175c29a875b0eaa180c1e880cd0b5e074c00486870c7220ac48a8347067a0bc400487bf161621342b4808900610336016860303a6033458a83d1161e0d341a78af2819b) (ReplayFast.packedGroup 6 0x20d455388c71292072c48e8911122e157c06a83a882171e84183860081fb0bc44a6863d128a157c33d40bb962a185c48a404d96163a2402081ad068e392c19e82691c6e360458784c1195a0c841648d1f0232163c17f85990b420efc1a7831315a22b5c74e83e70e023d3c7638f1501761e943c78dad1a6a1a1c31c89df1516081c16a85b703de26a40888a67058203f40858eb113260e141c1815508562dc4026410b8cfa20e40e18e37161e12441b0816f05ca1f04148825b0512161c7a382d91e3a20a47528e9113d638fc40589bf1a9212c445d826f0df608e40e78a3f021507be58782710d9a0cd442683e7105625241ad83770bae1804179808316ee2e6c1cd40bb869a0d3c56080ba83870b94794830e81fb26a458787010c72293c1e9872101fa0a92085c75b0e2903f63798637024d02ee02081ad068e0f9c1898ad715a2213419e81311d12392c1348e371b022c3c2608cad06420b2468f81190b1e0bfc2cc85a1077e09c474e80f51e9e3b1c78a8dad13be081c16a85b701762c3c0d68347062609c43de884d15a22b5c41580b10e02134c1b7811114d629f453f8007004e25241ad84cd0bfa0ddc048873f03ea01443f681330aae119408540bb8cfa017441c8373066a299c0e1855f0f7a21345878701092202ec05c879302e217f4017805101f9070e7948203121e32642e181af06f104c63de8eb11d6608144b1895b06ee027c2b3844b14ce264c242838507061204026405d995a3a2402083471a3e36b402e8ec71e2a3a74725833d04d238dc6c08b0f09820c8416481190b1e0bfc2cc85a1077e277c10382d50b6e0d3c1f380f501623d3c33e8839026226ec4d48a670582070c1a383211a3e04642c782ff13be081c33e88391c9609a471b8d81161e130416485990b420efc16a85b70f7a3d3c248836104ca02e40b782e50522096c14485871e8e0b6478e88291d4a3a444f58e3f101606bc64c82310ad21ca434a8731090a122c3e08a09046a1c5422441c39e52243c2e1829104b60a242c38f47149e22c439081371566070a098cec71d3a01041a3833d1d1232b41908d1f0232163c17f8dad13be081c33e883900ba3c5472582691c6e360458784c1059216642d083bf05aa16dc3de834f109a0f9c41580b10e023d3c4a4835b06ee0244041836907820b040988139026e2714172829104b60a242c38f47121e3ca405d802f017205bc0fa86c903dd017619e884d1d3a0f9c020834710562c3c3808f4f1d8e3c5431c86a50e9a25640fa87d514ce2584390835506e20cc41378a5f0d6e0174028845f1e510c4e58a89150c2d06b618981ac86cf0a2412d435d86ba0d662e182e506c23ca20d6cb0b105606940d68b0f07ce0cf4160884d14ce2d5c1ac88e1154e252448e8911122e03541fa4359869a255a1a9c8290b0e3c7436a4313835236b465683211a3e04642c782ff13be0dac58587ab034a06b407a80b1161e3d3c76380411e2a3a241f3833d05820f541a38e9d109a173c71b820713760cfc03c882b077e0da416a85b706a609c456b8ad106fa010478a8ec71e9e32b40d681a91b5a2c2c68f8e89016206941f383471d3a0cf471b83210232163c17f89df040e0b041ea89bb0b9e01e41b4835315a22b5c587827106d60cfc1df82d50b6e20ac233884d0f7a1eac07a870106c202ec0fa879306b220ac58587ab09a6009c53f84a3129205cc21c83b703b20c4a1acc359066a17f42518009040a326433e86a91072202c1b3437d9e520ddc75989490cfa29fc19a88390406243c64c85c30d520de6148880b04b638fc14489eb0b0e3a444c286d486ef20ac587870112c6256c07c87d50d0e0b4c21c82f508960384093436785ca38fc14889eb04b63a441448ea50b0e20a47a383639e3a0b621acc0b10d4a25240b9802f07620edc4f04353869a255a19fce4b04d216820c8c191039d03de269836f01ed0ce641286d885a30b5475285b705a20cce2df88390522243c196c2671e8e0bf2195c67d064f16dc41c85bf061f243c184c2911e8e0c0612d82fd8b0e0a22102cb0b09b6043c261405d9c9609a471b82050232163c14a82ff0b3216841df89df040e0b542db85bf0522096c14485871e8e243c41c82d11d4a3a4469a89eb1516017213dc921124e1a2212ec25d1d7a09ea14ccebb05310bee3e985c085d71f4c79b42e58fe2170216cc7f11e6d0b5e7558ec085ab3aa42d542d19d523b02164c54d0b290ade2c88594852b15342c942919ef61622144cf7b0b150a067be858884ff3df42c54275810e13720fec3ef12ea0f52005c1fd0c16081469e8657127235d417489df120229ec7548ebf10721fc479a8d8b11d638fc72989d31d223a9475d881d1e3a3cc47a484b31362002c2c9859907760efc2d285b70b860d7414883531f4907c656d8b1480c30f8c03041ef83de07c20e1c1c3050109b63008b0a8483104c58a4099813217ca0efc1df162108f608c866881ab1ef406a42358df22c2a0f3c08503cd08b60d782948453181c114409381262c220e8c69703a1054e1108152841706bc2524097812e11aa0c9c289032506be097827480af06a4127834d069e0914058849106de134c11a80570a220f84276822483470dc426f4195995a347c08c8c990ce1062e0b68aec830f202c16841818fb217fc13f417382720526023812c824b))) (q (ReplayFast.packedGroup 6 0x4420dec1bd1d21045678e8114837f06fc5c8417990723c542d38829051a05e20a0cb3d02f1017678a8e9d097e169433e8ea50b6e20e4414805c81430af40508140838b195c68f41c39026294457841bb9e3e0bac22e82fb061106d66b68043057e20a20d8cf1f05d506be26781bf160906b612b81ec822b0bac17d8114833f029404e8b0f066a17443578bc706850656250854e80e301c4582418796121c84128899d0a4105e678a8f1d05d61b542c3828906ba096a0b9c371048505a6744813d1d2209a44e941618cf210620acc199057d05562e18580828335b44848b91033504f674e82d51d4a0b5c193413590720ae417d870305223d1c17e825a8227044c58a41318bb226e4356837510961a12093c5f70e35049608389c88227238427841118fe60132085c67d16ea0074326404d8b8601e41488f3d1e7e096c231804d051103de048894481d70a4408940d9921e3d1c2c385a7105216dc78e82fb1e620e8a005cf1d054e002a06acd1f025d032e4de8161060902ee4de814080ff09a43214071837615aa021ce8910522cf47588eb3103215ac1d8876b0e250106021804111ba01fc03880430082135405d84d507922cc205dc285000e0f2429d407f962a2b6c3ce4071808601045878071069a0d3c1e48ad880e31fec46e8aa7007a2242026c99306a50106585834701aa010c020870d007a01c40cf86cb009a02ec467407180860354020861111e62b6c283898d03c2212441589af071a1c3407c81c50176263a026c00f014d01061a3804301aa1c344798adb135a0f9c058811105c20104415875d079209144248949019604f409d804d14c61d0c3b683b503b21462026c071035211c42e785ed0362107406c404180860f2402189ad022203543868adb05c220ac07b88cf11e61f9c2c2861303b6042c7948dad195a0c8407a86c11932038c2c786a905d2277c42480b102e603ac7a78e891c9609a412485a1077e0f9c0208f15067a3a740268b51129238dc10385a51b0601fc33e813511620a3471f807913d627ca085ca170d1a0c2a07bc0d51d12392c13480430d82326456d82490b420efc6d6870d02220b8407a8cad01c626b4479884901620f9c0208f151d3a20ac0038b51129205cc69a8f4f067a076c085807f138a03ac68f8d8302b203dc0b685a5092606541038f291c8205e4389867d1d2215b42b5828d15260a642df8a328223010c06a8b0f022226b456d803d00990456148832c82270bf41334111961e042e06a8043135a00f4138802681fb20ac05b40fb819204b2075c82b0c9a2c140b488c301f5038e08c8d1e81ab2c5430b891481972524352812d02e6032c03fc07f076e0da2065c051116e0bc40ec81cd07621fb205dc9d913ae1e6c053c9b90baa0dd203cc5c30611017678e82fb05b21b5414883008087010c1a7834d0255015e30183d0809f3a44168404d962a09c407140439616010c587870114d21e6c4dc85d906ea2c544b7891480872c2c1a7834d009a2c3c02184e90e0202ec4168007060e0bcc56087ce80872c2c1a3833d04d238dc1898e4b1d3a3a240268d81161e1304656832105923b1c0208f151a3e04642c782ff0b3216841df80430d9e34d454589bf04aa081c16a85b701fa0444138834f069a0d1c3808007004e2b043e74043961e01341f38347062601e47448e4b067a09a471b8d81098232b419082c91a3e04642c782ff0b3216841df884d1d3a03d43808f4f1d8e010478a8057136e26a40888a6706e20dcc44484f113ae2a8454d826f00860bc402786b700a201743008d350bae2a2c4df82551b16081c16a85b7014e117c0fa8a28814f3ca401680d51932039c0708551024e292c39080ea80bb0f9c1a38313009a2c3c38084f115420d3c1a6884d008204c4560805c80af3a241a38e4b067a09a471b8d81161e13046568321059204642c782ff0b3216841df831304e2213474e804d01ea3d3c76380411e2a029c0208b0f009a0f9c1a3831300f2093c7448e4b067a09a471b8d81098232b419082c90232163c17f85990b420efc138834f069a213474e80b10e023d3c7638f15000e134c1b78a6b004e0f841ff87cf025215bc69a824500ae079453680cb005a136c0898f29044a0ab464c85a51c7e01b420287990b6e27ac2ce878906d21fb42df8e910cfa01fc7528839080e20a4487829b0369029e05382f1005e0bd4794802d193206bc12a820705aa16dc06a856f01c503f6587870101a2175c34387db0146027c1e987bd1c6e3d3c090855f0d9a05c452a8481040a19f441c82e50522099c14485871e8e243c16c8f291e3a099441481a91d4a36b40c340eb9c7e0b34168404f95422c3c52f8a15009e08e2021c82b161e1c043ac85d10c721d3429981f50faa285450383550662293402186b681c704842eb837481ab136c1e9867d0665029e41583e7161e1744177894112ca020c1b44079869e0d34426882b07ce1c040d281db15960b0400381d300f2299c090836901a622dc4618114809b0134585404f8faa013a026c33d069e213402681ad068e20ac587870107ce02ec4708ad715a223b406a811114ce23441c5838f0582029c0ad88ca814f042c587827111da20d447087bd10561c0405387bd092202e40b78a09142e038c09240a781fa029c34a86ab01a205c407585d70abe0f6a06ac27111da) (q (ReplayFast.packedGroup 6 0x118c52280cb0e8a264c25082310cfa041c41c8e91121e3a940aa87130486152a043c82b1d3a2c2458585691a3e3a247948f1501f60324045829d0ba21004091894080430d1c10382d5009e041c043801f16ea075c01084068117347c08c82071c6e325c2a98d6d044a02cc0978b2f0b320eec1df8d81161632b47948f151612007c0838e911d4a0b5c41c890f01b2055440c81af0e2605b40ac854a803f347c64b86571ada04bc6ba8d8b161632b40438b75117605b44c8801f0196292a043cc970cae35b40978d751b1606fa00acb0916161f0c2b485250416072430086ab070203cc299400b961a1dfc56d8ec71e9e2b4456b8cad1e5238dc78a8c970aa635b411280b31612347c0978b2f0b3200546d689df0776021c4ce89a11d120efc04583470112081c5878d81046a041c748810f1612021c4d08e89161a1dfc56d8ad715a23b1c00a8dad01160d1c68f80891b0208d40838e91161e392c4ce8f4f195a3ca41348e371e2a35b464b8a7d1a6a195c74e80fb1d4a3cf479f8a4f0e42118c4da82050ff212c44c981b50015043e09e8f3d1e7e293c52382050ff2153c48487130ada0b5c41c890f1d3a1ee4026408b9c6e325c2a98d6d044a02cc68f812f165e16644ef83bb077e3d3c6568f291e2a2c241b78e9d068e0492043ce37192e154c6b682250166347c0978b2f0b3200546d689df07762c24586877f16161f0c2b48adb1d8e3d3c5e08ad115ae32b479482691e2a043c4768347164a392c30089010b46021c426814b1d3a238425f85a51a6a022c303877d05e62b3428084a101d6041c03f867d064e094458c89288117325c32b82691c6e154c6b68225016604bc597859913be0eec48085a30b4a35d458485691e523c54290811f04a2022c193874b038219f20a3cb09161615a413d8929123a21a41988a410a5205dc17340878efe2c2c4768b090f8615a45928601068e2f045688ad7000e29fc2928521023e13340438183109a0d140a5820b09020d3430b81f904aa251447781a515960244063850e821f38dc64b85531ada08940598d1f025e2cbc2cc80151b5a277c1dd8b0d0efe2b6c7638f4f15a22b5c6568f291e2a2c2474483bf021e3a741a38125840e0b5409285b71e7a3cfc523820508c603ac4c98111820e0442092c2d5195a325c58481ed020e0c9c10180ea821f00545848b0d0efe2c2c3e185691a3e2b6c7638f4f15a22b5c7948f15000e0dbc29082511d3a0d1c04480fb9c6e325c2a98d6d044a02cc0978b2f0b3236b44ef83bb1d120efc6c082351a6a135c32b82d50b6e16fc0838e911d4a0b5c41c890f1e8e1ac47a18f3101c33c740218199036900565848b0d0efe2c2c56d8ec71e9e2f045688ad7068e1e5c3d2884d01c226744d08e891d3a03ec58489a70efe268427387a705b603240d487c30ad229fc10e836f0ba6093c11d81fd08020fe41ff835b106e0244036833b09960e941d085cf061a021c00a81cd028e0b7a07dc0fb042203c42e740fb84d238dc64b85531ada08940598d1f025e2cbc2cc8e4b0b420efc6ba8b09161a1dfc58587c3195a3ca45878d810232362c10382d501f63cf479f8a4f1486118c3168a910ff2264c2a7867d149604940bc40fb84d238dc64b85531ada08940598d1f025e2cbc2cc8e4b0b420efc08c820705aa20ac5848b0b0ad23ca478a8249064e230452f8a4d0cfa22d42428631021d03864268b0d0efe0d1c3d381a90f4a2c2458587c30ad22f042928521023e082c24080e10b62052c470825504f624a448e85010342095c17940e196162c24586877f0f861e943d3884d04163a745688ad70ad21484128811f068a09a471b8c970aa635b411280b31a3e04bc5978599068e392c2d08adb1d8e3d3c7948f151d120efc130882b0efe1e9c16d81a90f2e0d1c58487c317822b4456b8a7d14fe0dbc4a9816b0112191c02880e10c5a03ec0b081ce84c3092410880f10b9d095e443822884ab20ac53e855712a605ac32380e107f909266b68c97025e35d46568b09161e360408c8d8b040e0b540f68327020e19f40d787e30a9e12e4525420b96122c2c2b483fa811b05d404641e594fa05aa0c9c19303c9078610e836f035901ce1b8807281d735b468f812f1aea2c2c105825f0489013e78a82d50b6e3ca40278e910cfa3a9407540219e2a008400f864d03c1091647587631ada1d2c47586bd02d9090e3b186bd116106fe4de8230823335b465681191aea36046c58b0f192e154c0598b2f16122a2430f81bf0a9d08d66b68cad023235d46c58c97046a23ac30d80050516133c2a74235823235d464b8b091b1623ac30d8199032901660b28058846332b464b8b09149606fc130422581660a52102ccc3198212840b0c67702c103ae41c8829121e3c742e186d501d5079671f867d1ca620e44e989c90229070671b8e3f03ca0702101c1af0cf9079671b8e3f1ca60792027cf291e2a3ac47598819097e25944588e89009d050678a8e9d05aa16dc7498ea500ba0b5c74488390ad605020bcc203103205e2101cf151072243c2db8327009a028c45841ef870e03720f6c2d5064e04f4359867c83cb09a44e941559e2a0b542b585b7167a170c78e81550daa3cc415786b11d623acc40c8f4312ca22c208ac5a7105216dc08a41e1938a0caa050cd6d192e195c4de80a116110446748867d1d4a) (ReplayFast.packedGroup 6 0xd1c1b780c90c1e06a416d823b05660aac0648b0b06de003c587877f0f8629442b4809303522c2c300879103a61c7c046409394e21dbc4f28a0113ea1a4435d8401109a0ecc46280a101260782050c647004e222c1144093841a0d7a043cb09161a1b043bf407f867a002a039c63b0f11017609f8b6e80a726e447c833880271c9447d84fc801b325c009400b801600345868b15159e0dbc52d82230b9d009619a819f032100865628b0e802310dc3e3400d961a0034010834f069a2c2c095879b002100863bf8b0c801b002c586800d162a2b3c2e7834d069e0dec56c401381d6050c009400d96122c2c2b48087001a26843e1844d00162c342488093178200841b68371159611c405c834f063604ac136805280432c34052808716121b047638f4f09ce09a40068b0d16160d1c7258e37192e154c6b682250166347c0978b2f0b3216842b489a1001632b41b0802503521eac6d689df1202168c01084e7004a1eac0d28bc115ae23845858503068e2c242b489a11556003c029884d069a173c30b8345018e036c52980910456251400182e300e607e2010c0210fee2134044814b1b021d1411a810700fe017474985631a6a0282052cb0f0111024e58480870d823b1c00684bf1e9e139c1348b0d16160d1c7258e37192e154c6b682250166347c0978b2f0b3216846ba856913421f0c226800b195a0d8478a80a51612021c00688e1161a2c2c28187c300161c6404988e116122c2c3e189a1090210cc49289270fc2055c469409384ca06a43d582630ce61f6c3ea809304ca06942b489a1109a173c1a280db03f203da052cb0f1b061b8c2068aab01e23a7448083d70b4636b411a810700fe19f441c81151d4a3a4c2b189090a9e050c267822b11da1204219860102e22034250402196122c2c3e18569134212042198021124a055c0b340738faa058a029cb09161615a44d087c3089a120421980211382121440689270efa1e4c029814f0a71009656b8b09161615a44d087c3089a140c2488471017221342198319138201bc439834506222494493891704da059421181ef08562c64229818515d500360068b15122a185a009cd6d192e347c0978d7516161d2c05b80a502d900360068dad00263a7468f808716121b047638f4f1d1238dc64b85531ada0894059812f165e16644ef83bb077e002c5868cad06c23c545848347040e0d341a782d5025616dc5878d81046a041c7488ea505ae20e4172829104b60a242c38f4705b23c744148eb11d6606bc4af83b104be0fb402140138026003458480870d822c2c3e1856909ce002c5868491159e0dbc555860f161e1c6402c87ab068e003c03984810c2e173c2628a5303a608ac023882b000e111c21e834914fe07d4012407380162c24586808700262c2c2b487c306de1b0430780590f56139c28281650c2e119c262843b085d0096012812c80b32b3c273849108e202e41a3824f0b9e11ec007861703a601ec0d680591381004e586800b010e2c240628013159e173a009ce9d1e9e3a2471b8c970aa635b411280b31a3e04bc5978599001a36b44ef83bb077e1b0476383611e2a0d1c10383c701120b546c085b7046a34d408381c51d223a9416b883905ca0a4412d82890b0e3d1c07082d8801b2c34005884d1612021c36080c9035202e41a38ec71a3e3a242488f4f08e20f5c127847b001a004c10d84cb06e203c403982cf161e360408c8719019a024416d8b0916161f0c3d387a50f2e082c5a381fd023a07fa066c60f035a34d46b68c971a3e04bc6ba8d8b195a032c1038e9d04d238dc64b85531ada08940598d1f025e2cbc2cc8e4b0b420efc5858cad00160d8478a8b09020e064c0a08eb11d6606bc2b1896512be0ec40b680cc8197007c05286bd0196292a066c3ed0a95032e68f8c97161203340ca40b79ada325c68f812f1aea2c2c58480eb0cd61d2a043c77f1619004658780cf00221ab4053400b8016021c5868b0f04220b041a74087961a002c58782111659002e0438b15001602dc47e80fc816f021c58a800b01fa23ec5848b0d0efe06042ec80110e321f6405b8211165902de4dc882b12822e045348535014e1c9c0a68573062a0d1a043c087122a185a043cb09161a002c05b8b0f010d02de41580b7002229fc47d877f109e2c2a005c00b069a0d3c4ab400b80162c34043402196122684240843302e21214406853c80172c2c5878b0d0efe00840058093161a1dfc01088ed16122c3c2cd87190016180428187c3000e1ed43ed87d511a623845848929124e1fd4578884b028d024e4768b090b361c6430085030f8615a44d082410226212c30380931532248c43b87b501171f540be4087842203c42e7402180422c3c586821101e2173a010cb0d0042084407885ce80432c343bf871916121b047638e9d1c6e325c2a98d6d044a02cc68f812f165e16647a78e890016360408c83bb077e00843038603000e0d2c69a83350d5a0d1c103804f020e08d400f8dad0f2a0422010ce891c6e325c2a98d6d044a02cc68f812f165e166408c83bb077e36045848b0d0efe1b047638e9d1e9e002c7948d350042347c64b8b0900162c343bf8b0b1a6a195c7448e370aa635b411280b3025e2cbc2cc811907760efc6ba8d811b161b047638e9d1e9e1f0c6568f291e2a0dbc1a38207010e3cf479f8461148e)))) (q (q (ReplayFast.packedGroup 6 0xd1c585879b003a002c58689b9002a2c54584837f006617fc2b4870d00e62c34587804b069a04aa039c02d10560bcc42685cb062a0bd40898695172e23e42968861047d007600e8b0a80ab3a7416a8c97161201541938203050d01a658a89cd154623841e54059834a05bc48c40459e9e06ea00ecd35192e347c32b80d11e523a742a980d50b1e0a5471b801d1b5a24dc5288b09010e1f0c2b48ec7002a2c5413481c30542037474480691e9e32b46b6800d165e38fc4ef859d00e60eec2d18059008a01e40838e91014501661348c970aa634d406a858f052a38dc00e8dad126e2c2400a808714a2034458a82a100d235b459789df077615a43e180dd195a347c32b800d1c7e16742d181c31d1201cc11e8f4f1e523b1c5878d83081a01641a340a39d4a032a022cb15054228143be87190ad21f0c051882b139a294402288fb0b52063c14982f11136228a077c9fd06ad011615089cd14a21f0c2b489c10d221df40878727115a2234022864681bb2944150879b003d03465848015162a0a84586801d010e0374068809281bb2c34587807a80d701943e1806b01b9034624881ab0c0211c40e980d081bb2c5438c8065087901e674481071d22031405b8839057201e2065ce89192e2c2441480c71d623acc40c81af0e260ec4203819a80f703c410885ce80b302dc6b68e891d3a362c12281071d220314752845d1072010c06e401f86a2016200ec015162a021c1a3807b1e9e11747948b09038603bc65682a11d3a3a241348e4b192e154c69a80d50b1e0a5452887c30ad23b1c71b8d1f0146195c11e82e90b3216841df80691ada007458680f101e500765878d810232362c10380cb016e007c08381351d223a9406388290e2606bc4c9801d0b2e152a034c11703ce01a2079c2110b9d01ee5848015010e2c3458a82a10352070c52887c30ad20f5c13281d306e201ec20d81031381015e02b80f2819735b46568d350195007e69a867d018a3ac47598e9112ca007c0834103934e1aea077cb15054229443e185690f360d440538317066d03b65ea84f080f3117403c40879622032404340e184d229ea013c0270395037615c80798e0601e202ace891c7e135c02a40db920229ec05b81ed064e274c33e8e531032062c71f40d1884203b2046c829168a031a02ace5302d1005602a8b09002a03743df808d161a0d1c41580d1005a036c53e8007172e2c2c2b486950a5e14243d5884d12a6079206dc9691612005458680dd01a200b40468055068e2c3c38086870f26087c00780fd161503663148b0a81a32c2400a808d00aa03741a38b0b01a213dc27740d1961e1c0406886870bae1e4c0048103001e044a044c7010eae1aac36e4055961a01541b7808880ab005458480dd122a03bc1a3800f161e042404680151612037448a80ef09de13cc1b780d9161e0f441a3800f161a2c2c06d8055001203f202acb0d161618042488bc10f7e13341d785f1019a07f4132834d069e045c1fc866714da043c028805481b724541a3800f01ba005404680ef16122c3c5868b0b0ad21efc2778bc101c20a7417880db001203f2084cb0d005a03f458540db8be2213406d40ef922a001c06e40e181c20dbc0448b0c81c32c2400a808d01ba24545878a7f000e205c07940dd920a2c32066c1a9017102365848b0b122a00540668347161a03bc0848b0b0d2a15a438687bf01c2003c07b860113821df406e80b903aa057c0bd88ef0b9e1cdc14b8a8310ce1b6c449808c821300b4003800f01fa2c3c1b7808881df2c2448a8347019a00545868b0b0e1a1efc0778915002a03343868b09161a03841a3800f01ee245400380cc81df00b4003800f03b603f45878109022e043c0e9834d0b9e056c07741138c02043c4ec8acc821f18042ae81ca821321a44a9884d0d6d03f61e8827101f718040e5872710dd03de585862703b6213400480b902521262079c2a116910386386860311f60f44317809104d5036e34488730622120446d843508e1036626484ed0989028e58580a3013e1d24528815c819f2c2445e82f109062d8a066c9051619031e2b683c2818b21f416b40b79d3a0b52038ca9300e2150a052c27d0d8902864dc8b0f0bb220ac4a087d90e322c6c2048021116604c2046c0c503d5021e3748b0c802b005448a406b85ba1df2013c341066a16a2012cd6d1a3e36042a78b0f161601ac38b4015961a01fc5858a51161215a400a802511560d1c00780270f360d4402cc0a7066e0c5a013c211162219944034025961e0054586807f1616294458485690efe1f0c3ec87190f360fa458d89b90bb2060419b8024802b2c3400a836f01110056586807f0efe2c2c5848b0f068e003c0438093035601fc5868b0916161dfc0e1836f0f8615a402c808700fe2c345848b0b0efe2c3c38c87c314a22734003882b014201fc586877f161e0d1c4158b0b140a001c4e68b0903860dbc00787190c021b340e988fb0bae009c2d48275002a269c20d808d0b9d00565878b0916161f0c52885690a421aec00a829f112e2e22050ca71099a0a0c50089f514fe191c1fb85eb109a22141d940938e322c2c3e18a510ad205c453889ff140227d434886bb0efa2b4c4d284cd15ae21343ea83b305da108c38a833080b32b3c02c89b30b9e0f7420f8172811b24640ba8556810f01fc5868b09010e) (q (ReplayFast.packedGroup 6 0x3a4a013c9d31d25008627589fd045d004e0098b14802b026c04c400d865e0cfa005ce9d04b90026004800b069e0d3423f40098016185c5858b15002a2c2401380090c06012c56b8ad10f421e4c0264009868e09a47258e37001a2c3c2608c970aa636041648b0d1a6a03542c781510b3216840138dad13be24042d18b09002a2c5402b8f151a3e195c3608ec707a203640ef8f4f1d12081c0258ad10042202c0838e91005a2c2400a8347162a1b047638c970aa62c3469a80d50b1e05440138dad13be003458780d91d12081c68f865703be015c78a82691c9638dc2608d81059216642d089010b460f443df8f4f00962b44010880b020e3a440628839016e16dc1b0827100de0b943938cad0522002412d82f303960cd4144848b0dfe161c54d8f4700aa0b6478e80c70e262ae42508033152100b6794802d01a204f2026c00d161e2c5400582170c72005458486070c060d1c02b85690f7e20ac13882f30d0e0b4c3be8727066a122c5cd87850dfe2a6c0f781cf01ce094c2254033949a28ec37788c116d500865878015001a002c10b8c97161226fc11e80331a8e352465680b508921f643ad802080972c2400a8b0f001a002c10b847d0241009e005834f069a1ae200fce9d00e100563bf8b0c801b002c03f8217001a00542a38616801b00340058616801b0d1c7258c970aa635b471b804b1b5a02cc00a8d3501aa2cbc4ef890100fe2c245858d1f0386195c7a78e8901c200340258015161a2c2403f804d0016085c426834f069a11fc58a82a1161628143be856914a201ac3e180530f561e3c366826507d2009c19a841108420bc40c7845b07650036794801f195a00340274053962a0a84049404f9d120d1c0838e9104d2392c64b85531ada089471b804b1b5a24dc2d080b301aa2cbc4ef89010b463b1c03f8e9d014601e2026cb0d161e01ea00fcb1505422c2c2b487c314a21e6c00f404b8016086410d85ce803b2c5407684fc802b1dfc586400b9612021c00580150d822c52005c04d1a6a325c68f865716122c2c2a980d50b1e0a5400e800b010e0d1c1348e4b002a2c5478a8ec71c6e012c41582711e9e01642ff86030c0e1df4656872702420bcc19a88ed07be200411e8ad715a21e9c2458e8905d236b454d859913be014c2d083bf162a23b47448207016e16dc7948d1f161609a47258e37192e3a740278f3d1e7e11844da84630e8a264c576811080b3005458a8087068e2c2c0258f4f003a002c0268271161a20ac584802d1e52130469a8c971a3e195c2a980d50b1e0a541348e4b0f7e3c547638e3707a218a407e87271d12025447c83df13ae2004090848b15ae2b4454d80d100660ba42cc85a1077e014c02a8059195a08b411b820700b62c3407880f280b704f46c08e910aa2292c083405990562c243df8089019e016a02acb091a8e35242588ae50df61e1c14e40539522128452f83928067325c584823d137e32b40198ae4809f2c5474e8053195a0162025c015162a00740058087009a2c245858569068e1c343df804f15ae2b4402a86030c0e1e4c3d08061161a2c2404380550c06181c00a8b15003a002c0268b0b009609c403940618c7220ac13882f305a61a1c3be8727066a122c3c286ff09d62a6c0f781cf01ce112c4d482f480b302dc1938d1f1616325c584867d1d623acc0d7896501b5015600e800b009a021c5868b09002a2c541e88b0b0c52015402785690f7e0164585801d0016005458a8087161215a438687bf01921e5c16d81e90f4a2134066863907d22054030834f02ca17ec160883d005d016641582710e4e002417981cb066a122c3c280590e6614944d381730b9d015600e800b010e2c2c00a8b15009a013c1388b0d16120f4439380550012012c03940098f7e1b342fe8009069101ce0e58001025501be01989b9011200ba02acb0d162a0f4458582710e4e2b5c24885690f7e220c3d281a9019a1cf4028855d090a01bc37d86f505e60cd411c848a809f007400a800b010e01345848b0b009e180c3038120809f021c00a801d001601345868b1516122c2c2b4870d0f7e0f442f180f7017223e442387510312043457783b315360d3c027808b0c720fa4178404f800204ac586404d868e09a47258e37192e154c69a80d50b1e0a5409385990b42347c32b801d00162c2c5848073195a08f437189010b46360c6c58b0f010e005458a870d1e2a3b1c0658f291e9e0154301860705e623447448207016e16dc0278ad715a21e9c6d68273020e3a44062813d10723cf479f8251121e11845238a45198601343a280e50ad9013e0058b1505e62344656804e80ab005458a8087068e2c2c0658f4f16122c3400e800b005a3ca41348e4b1c6e325c2a98d3501aa163c14a81270b32168468f865700e632b411e86e31202168c6c18b0f1e2a3b1c3148e89040e037456b8ad101a2015206ecd35192e347c32b855301aa049c00e800b16162c240398cad047a1b8c1a38629002a032c7a782691c9638dc2c782950b32168448085a31b062c3c763804e80ab02dc1938e9d00a9034658485690f7e3cf479f8251030e291c522850b05e2129c0e7404f9d12081c05b8f291a3e392c78a8e371d3a013c08380d1064e0156085805481a3347c5858c9716123cf479f8461148e29142508745050d032e5868b0f00960d340954073810e) (ReplayFast.packedGroup 6 0x4a053c0e5014d054e072818e82230394088410f81ca043a0a7c0e50ea1052e0728166821b0394086402b81ca00aa032c0e500c9042e072810a818f0394063410981ca0422081c0e5020503f607280fc81ef039407b403d81ca00f2037c0e500dd052607283ca812f039404b414781ca233a071c0e501c5050e07288ce82830394444413f81ca1b7a070c0e501c104f6072824a819b0394066413581ca1222057c0e5015d02ae07280aa814b039405240a381ca028a042c0e5010901f6072807c80db0394036413181ca29ba068c0e501a1018e0728062825f039418f412b81ca20ca05ec0e50179017e072805e80930394024404781ca011a01cc0e5007104a607281f0824f158c016412587760514046405b9d3a016a091c2b900f502566b68b0f1b06103404a412183e62c2202dc26900b500b6016807480f71c0c2e1807b000d047e7258e3704d21b44027407f99321ecc03f40578362015a08ece37095a00b41a387128233009471b82690ac501fe03f8041161901fe6b6807e822f175c49e81cb0a4e15640e7410183c615a4080408f9a6a1ad202ccf1506c60d6402c8006811b3a74025401b80360b8405882cb029101d6752808c809f023c02d404b8096013c25f807480c3392c03089a300b5021e2df8086809b3a2474e804c822b347c3ba40958c820252089c041161901fe68f8b0b025e195c03f409591d636b404a4087810e001a029c5b700a5039607282210446173a029c5bf00a501fe320806680ab023c36883471c95014e03f8007800e015402940ff858a188c07f40d58106035458a40c7806e1c8a037c06d082900d601a806e8133031c0374073813201ca03bc0770509001e003825a8197032c03540078512001c13f40cf819e2c5202ac00700a902860508b14814f029c58a41118d822c52087c2a1162904361ef8b14805700ac58a410b88162c52084c50d1629041e5bf8b1482072ddc58a40fd906a2c5207bc5bd162900f601e8b14812f025c58a40f391c22c52076c8ed16290396003821e81c71fa458a40e18e3e2c52066c749162902be1ed8b1481570dd458a40a5866a2c52051c3231629021618e8b1480fb23e458a406d93ae2c52031c8fb1629017e4e68b1480932a7458a404795a22c5201ccad7162900de4ec8b14801f07e40d040099d3a12fc4c04007868e00241f3836f14ce001c4708037000e238406680090c2e0f9c1b78a67109a020c26c8b11001e2c340d28b0b019a002458880070a062384020861707ce0dbc533884d09b203845878719159e056c48c80af049a05d40d08a5f051e2c02007c00f1616140c1f3836f14ce2c340d2804102a623840708b0f103e136438c8acf061a056c48c80af039a09340ba81a114be000c0528b00801f0e9c4aa81a0800f002458680410c2e0d341b7834f07ce020c26c83a1000e02ac0ad8486800f002458680410106185c01c8247161a028c1b780cd00120f9c04184d9073a0e8402f803902a6073402380b10c2e1ffc03681d51616003c533860f14d6038458782c505860aec031874300fa001c04285d706e9001e58681a51622180400387a9069100e61b780cd00120f9c585800f14ce2c442e781d30c0200e41628b1101c22c3c003803714fe0a0a01cc36f07ce2c34020808309b20e7430b80b1009200e40708b0f16221c64003803714fe10f2057c1a110562c3c38c88b902362304355817f1601028e4d688f3019a002458680af01c22c3c5888719000e003c051882b007a0bdc09f87cb0f62072c3568b0b0c02186434f87d51092262c3b68a5f034d0386586806b01c208442e740e186f6084a06ec65d0cbd030610b82150a8d01de03b821701ba2c3c0608719122903060608077042e0a8c58640dd961a084407885ce817f1d4c1d8894880ef260c4c48077162a13f458680bf1622184c30a82f2817f0ac40d480be81b70c4449285da80ef01dc315861680ef03340038b10806f185c2e78077105600da06cccad01c5025604a8b0c81ab1fa402f850c817b2a5c58a4095812a02f410c821b0b9d02f605e82b105b607a2068c8f3162900e61d0802900721dc2066c0cd0011033e41a86d2819b16e458640b589fe2c52020c04100d502be56d80ae8117392c045409985920a542608d6d0165022e71b85a1011501f61048098808302d40208b1080c701b403e80628013002419e406b867a002202cc05700d60162065c0b51622010458640c99b32271a063c9a3006b00d41b2899881171b441348b03040e19f404540b5816a2c32031c063163d02de0cc84da816b06a402086e6814704fc01e82f2813709a4744899b0085017658a88f3007a017204cc2010399025619e8008812709a44cc408b907226640494089809a3a9433e85b710522a4c1b1808b01120d8479440939d4a20a415c808a81130bec044408b8e06170c029825b051201ee02b805900f61b1a044c05300ae0d9a033c8eb00ce01e2043c85100ad01fe41c890f00ad01ee22e8f1480f317e413987050c35009e74e802680b719f406284bf00b5009e01380c51d4a2db2039cd83161e103416440718d4a2d9a030ce4b1346018201ac4ad006901be72581bc80d70d8479486c680c309a4047405b9d12266202ccf4915bd015e7a38ade80ab3d3c14040539e9e0a42027c5a305a901361df82d48097168c2d2402d8372))) (q (q (ReplayFast.packedGroup 6 0x7c058834700a2001c1f3882b002a00040fa8773002e34d46568d1f15162c3c3ea8e9d1c9636b419080cb1ada02cc387815113be0cf471b89011b0219040018005023e0034134804b1d8e20e415c86d109ce00e40238e890022024439d81331b3204e409b809b160a05b402c80bb00890046035882b01060f9c2998011036e02ac17780d70742256c07c402187a603347948f150031006e02f882b1d623acc26d895b12c628d435581d1167228b200bc06b07ce299c3a74011802201aa00ac06b161e1744299814d0023250c4a0813d14cd001e0358b0f003e32b458883e7068e032c6b680831a6a360438786410006001419e84e71b5a0c84059815113be0034197882b0d56136c003837114ce0084794802f0ba203f44a089650741001e00f8b110016000c58786ab09b632b41a380cb1ada34d46c0870f0c820014586833d04d236b419080b302a2277c006832f069a3a74763812f1596005400b800700d62c44005801f01620d1c586833d0196020c1f3834d1596005409c810102ea173c48c8d35195a2c3c7638dad064235b4059870f001a05444ef80031b02190400286ab1a3e2a2c74e8e4b1c6e240408f8269009620e415c86d10922099405c8a13143a287c011884d020a0044067823300b2365c04d40079e52001c045801b116100861348e9d00163b1c097800701160f4c00dc0fd1d110056588800b003e0d1c69a8cad161e04bc7638b0d1b5a0c840658d6d01661c3c197800d02a2277c19e80031b02190400286ab09b6347c5458e9d1c9638dc480811f04d2012c41c82b90da2264424d80071e52099405c8a13143a287c426801100b2026c07e896c802301ac273882b01060f9c034810f0836107c09e839b0292046c21c89fd110e250c3a6811710e900163878dad00ce2a2c68f4003803e2c340658d6d195a34d4387834d1b5a15bc45d80a5000a2b2c001801100f22a2c68f401182ea037c07480e7003e2c4400583470ade065c04e8e4b1b5a32b419080cb1ada02cc387815113be2c3419e8e37120201440068ec7161e1b44008881916fa19bc4588015161a12441548264802b3ca400c8f1502a627bc4fe8015113a197200ac0e5020d00460cb8b11003e0cf471b800b068e392c6d68cad0642032c6b680b30e1e05444ef890100aa1b44006832f1d3a3b1c58780111e52099405c8a1d047e052442689ff00da024c00a40119d3a002c763812f000e022c79f8e89140e006c008814880072c4400f856f000a02741a68b0f000207d43c987d500d6014458780b1105615bc052812d027604dc001818d09ce2c340418039008e0f9c0978acb0042175c26e82930a66251448e89bb067a26a444c81b709f22c8452c81dd149a125457f82ec80430294586882b039604c4015814903fe00fc42685cf02de00ec0e687c7015e118401040159e2a0222008c5d712362512003ce4b0f663a7471b808b0da23a2400c813f1e29001603580a501060f9c0e98371039604c44268010800301ac0288b11003e2c3441580cb008e2c3c09780850a7203840488005013e000c2b780e701be02940e58131005600040a484eb03661c9c08180150f8e001c03584eb161a020c1f380b11236068c1cd808108ae2b2c1d883ad039a2d341138426800f237c0d1883f12922b2c55e88a70afa028c12c80b9047d00165878b11025e14e401c804707a600140cc86cf0c5a1d943af803d067a01ac00f8b1100160d1c0658d6d1b5a32b419080b30e1e003401c80470b9a3a74725815113be360432088eb0f66012c0708b0f025e14e441583e71d8e047c211872701f220e40e382b90fc600a40038909011e26f2014c06b038e06840078b4b033a1a241888752800b01ac00f8b11001602c40708b0f025e36b46568321068e032c6b680b31a6a1c3c0a889df001a020c7258e9d07ce03d47638d810d86073c00280350d9a035c05480d3099a0b143e18029193201fc14581fb01d6012c484806110720ae419e8031023a1c4c03a8058807b05ec4d488a7110e07dc22140079c96268c763812b067a3a243898006806b20ac05281cb026200d444c86fe806b01c4194852d113a1baa00fc34701422c4200dc6ad01da072a005c00b1619006674e808d009e014a003c035018615ac17d82af00ae001a005c00b161626bc30880d1003201745878041025203dc085879b07de02b427380c70342006c053806f0206085c04082770399006e035830d01a226b41f3882b017d002e1a3806b025201dc035833d04d23a74725805d1b0601046b68b0f081a0adc71b8cad064202cc18185990b42044464c80d90c822a24480804b135a0b8407a80d100323a2404184e707ce347c2a780950da2047c4cc8ea5041e36b4484801f0ac60ae42b581a109f209e4005882b135a2124068801900ba2c3c04c82170182051c02c8a1705320c94582400b9e5201ec14c8819080e34d4005401980d6006402e8b0f0422212406880c7105600f41f38083069e0b0400d80a7086e0432036ce890f06249417c405d825204bc0a1806d00b902661638091127d009e744809913460314061802702450206040842c81e7039407940ed81ca03b2044c0e5011100de0728036819f039406740b581ca02d206ac0e501a9022e072808a80bb039402e401d81ca0072022c0e50089028607280a080d30394034401381ca) (ReplayFast.packedGroup 5 0x164415882912823a9439d80c91331001e69a82691b02007c656832100e636b471b8937161e044c78a8d6d0166000c0a889df0c822c440058ec7193204840338145024a01542db806b1a6a044c00f8b1100163a7407a8cad1d8e36b400381990b2e264c33e883900b220a4752811d0049001e035801f022635b46c081fb1c6e2c440058e9d1d8e36b448484ad00b620e402c802d0e260d1a001ccad0e1d000600f8cad067a1c3c58880010d962c3c001868b012d000e035801f16220d1c0658d6d1b5a32b419080b3001a05444ef832f1b0219040018f150002075400b83e7161e20ac3568037002a001c079814b12360682003ce89000e3ca40174007840e2c440058ec704d23a747258e371202012c2db8dad000e23ac3b185971162264c04340079c9638dc48082691d3a1b440458019103221ea001cb11000228145874001803e32b41908b1100160d1c0658d6d0166392c74e8ec71b5a36045878d350e1e0544320800d13be000419e8e3704d22404025800700d6000c794801f1622002c1a380cb1ada36b4656832101661c3c0068b0d161e3604320815113be000419e82691d3a392c71b8901009620ac01c804707ce3b1c04f88bb0ace230c42682f5116a26a45338a5f06e21fe42a4808f11d6033c4de805512120022003c00500aa047c41c82b9000d00263898026800701ac00f8b1100160d1c0658d6d1b5a32b419080b31a6a1c3c0068b0d161e3604320815113be000419e82691d3a392c71b8901009620ac01c804707ce3b1c68f8a8b00ce0154368811f10720ae4003809f013a000c2b388c300b2213401788b51352299c52f83710ff21524067809a800f01ac7258e37019636046b6801f195a1c3c3208b0f1b5a347c54580670da209a419080b3001a2c4474e80f500163b1c097800700d638dc6c08d6d003e32b43878641161e36b468f8a8b00ce1b441348b110072011c74e80f500163b1c0978069021e294400d8e8913323a944148045055e15ac08c8c9901f615a43be85d700c613740a9862101dd001e78a8059000e3a240768127004a326407d877d10b5001e13480cb1ada3a74588800b1d8e36b44cc8ea50012022405b8042800701ac04e809f161a0cf42488347105600e41f38a5105e2213401788b505da26a4533801714be04f40d2816f02a61f0405e89fb113e0ad2000c06b1b5a007c65683211622002c1a380cb1ada02cc69a870f02a2277c0068d810c8220ac72583e71d8e2c3c19e8e371202000c13480050da2001c00a802100d62c44587800707ce20ac00a80010faa07d400180510072011c3b98017002203cc4118033001d00460358b110016)) (q (ReplayFast.packedGroup 4 0x173a000c06b00020d3c5868ac106990006585806b16220f9c0588b0f025e0004041800300ca007409e807d0c0200145288007001202d405e804902120c44007806b00022c3c588812f0006007409e800b07ce002405a81090622020c07180b1000a0f544dd807d00ca0764006400f859604041ab80ff09f61f543ed833110ea27043488726801b2944502882b03961c9c2af865d01ba10e45ae400980be000a003c06b025e007409e80d500be02d2002c06b16220f9c5878001010604bc001801d025604f44d54003867a360400f8cad064201cc6d68e37126e2c3c0898d6d0166000c0a889df0c8209a469a8005024a019c5458d1e800b2c440058f151d8e16dc587801f000236040898d6d000619046d68cad064202cc0a889df00e638dc49b83bb000e003409e80091a6a09a45888e9d025e01bc01b877d087a175c2cd8945000a0d1c0358b1100160f9c273808309f23a2471b8ec71b5a36045878e4b1202047c36888391332016475288291d62257c1f6811501350036035800916220f9c0978a67105601bc01b877d087a018c149400980d615a41348e3709ce3c540418b1100163a741f38ec7025e36b405a8013028204d40a78601087a0d1c53383a101b63a24131861d1c96081c3ea87db06ae013452a8a4d0b6e1f8c5a5867d1072) (ReplayFast.packedGroup 0 0x40788b0d0422))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4004800080a000000040000000000004000824086008000020100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4004800080a000000040000000000004000824086008000020100080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4004800080a000000040000000000004000824086008000020100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 53, 75, 85, 86, 91, 98, 101, 107, 122, 174, 205, 207, 215, 231, 234, 246] 0x4004800080a000000040000000000004000824086008000020100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 123 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 58) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
