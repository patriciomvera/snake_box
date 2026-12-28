import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb8d6a236)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17627c4d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf0dda256)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd7da8248)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x20230440841)) (.fork (leaf 0x1762bc5582b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc39857) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x120810)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xff5f725e)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a22c448889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe3dc037e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x115623444)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de3a4738a7)) (.fork (leaf 0xea1cc32855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10413f) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4f01e)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf8dea25a)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12689c)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3345688d)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x110619430)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd0d9a244)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd619431843) (leaf 0x131832)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e27c4b893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe95cb252)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb0d5a2b2)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x138840)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbdd742e6)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de39c5786f)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdbdb024a)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2c45682d) (leaf 0x2b5))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10de14266)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021e434839) (leaf 0x13666527e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1025fd260)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a25449815) (leaf 0x1478de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc6250)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x118e2a26c)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d432835) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11f80e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2102202402803004)) (.fork (leaf 0x1c62cc51883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfbdf03de)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e638c698b3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12781e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1de39c578a7)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11361f26a)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da394668ad)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd45a1246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1328b4)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x117197) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb4d62234)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1398c2)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbbd702de)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12c828)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd9dac248)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10ce12266)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x106a0b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcad8e240)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x15222414809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1005f93f0)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a625c49883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1288a0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1a233c668cb)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11762726c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d432855) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x6604c)) (.fork (leaf 0x14227c48821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xfadee25c)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdfdb824c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee35c5b897)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b434)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd259d338)) (leaf 0x1121bd))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda19416825)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105e04406)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb2d5e2ba)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x11ee36270)) (leaf 0x1181df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 31 5 (by decide))⟩,(bitC h 46 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da39452865)) (.fork (leaf 0xf21d439865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12d8aa)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44680d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdcdb224a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c440871)) (.fork (leaf 0x15a2944682d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x134838)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x107147) (leaf 0xced96242)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1035ff260)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x117195) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3ac728e3)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc758723e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12f82e)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe2dbe37a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x17e2ec578ab)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x114621440)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x109e0c264)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x112a23)) (.fork (leaf 0x1b22644b889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xeedd63aa)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb6d66234)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x122e3e272)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61cc31853) (leaf 0x125643484))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb9d6c236)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf1ddc256)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1922a444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd8daa248)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1338b6)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239c54869)) (.fork (leaf 0xee1cc2b837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc9d8c240)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x12222408809)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x150870))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xffdf825e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13625c49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe45c1380)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba354668c5)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1368bc)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12e82c)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19e27c4788b) (leaf 0x144858))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdf5b724c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de33c5788f)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x110e1a432)) (leaf 0x1be36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x104a07) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619431843) (leaf 0x105603262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x11de34270)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12964b276))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11d88a)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023fc60881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xf5de4258)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x114a27)) (.fork (leaf 0x19a2344580d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdc5b124a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2f4568a5) (leaf 0x2b9))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x10e615266)) (leaf 0x1181d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x102dfe260)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe75c7250)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be36c6b8d3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1378be)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 7 (by decide))⟩,(bitC h 43 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xea1942a835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc658523e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfcdf225c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e638c59873)) (.fork (leaf 0x14224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe25bd24e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1622bc568ab)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x113e2043e)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10960b264)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee5d5254)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb5d64234)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x121e3c272)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62ec4d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf3de0258)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de39c678af)) (.fork (leaf 0x15623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12589a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2b45582d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10d613266)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021e43a869) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xcbd9031e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1308b0)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5250)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3ac668cb)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x117e2826c)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc4581300)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x6a054)) (.fork (leaf 0x16629451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfb5ef3dc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe05b9370)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c4f89b)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x111e1c436)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2022043c841) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd216424809) (leaf 0x123816)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1548f8))) (.fork (.fork (leaf 0xea19431845) (leaf 0x106e06262)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x10d197) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12a8a4)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11a804)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11fe38270)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1d439865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xf7de825a)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4748d1)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdd5b324a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2b44682d) (leaf 0x63e))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x10fe18268)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa212423809) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e00260)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e27c4c897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x129822)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac738e3)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11be3026e)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1d239c72869)) (.fork (leaf 0xf21dc39837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc7d8830e)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfedf625e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16228448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe35bf37c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1722dc5a8b3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e22442)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x124818)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762bc5588b) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12b8a6)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb7d68236)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13a844)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 6 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x125643274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb956b236)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d893) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf15db256)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19226444809) (leaf 0x142854))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd85a9248)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xea1942a845)) (.fork (leaf 0x1d62bc5588b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x133836)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc39837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x120890)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xff5f73ec)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12e25449883) (leaf 0x14685c))) (.fork (.fork (leaf 0xba15429845) (leaf 0xe45c124e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13683c)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xea1cc32835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x10813f) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf95eb25a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdedb624c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be33c4f88f)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x110e1a268)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf61cc3585b) (leaf 0x140850))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd159b244)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x153876))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1318b2)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe9dcc252)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb155b2b4)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1388c0)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x11d80a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4d897) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf55e3258)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdbdb035e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x20238440861)) (.fork (leaf 0x17a2b45288d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10de14426)) (leaf 0x3b03e0700d91ac3204c058))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021e42c839) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1025fd3f8)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa25449815) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe6dc638a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13783e)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 6 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1d42a835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11f88e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x610a212422843084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfc5f13e0)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e638c69873)) (.fork (leaf 0x11318f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12789e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee39c5b8a7)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x113e2026a)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd4da2246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x108e0a264)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xeddd4254)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb5563234)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x12163b272)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbc5712e0)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d81b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12c8a8)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13623c45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12581a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec5582b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10ce12422)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e43b839) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x103145) (leaf 0xcb58f240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19222424809)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x130830)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe5dc4250)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11762744c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x6704e)) (.fork (leaf 0x14e29451883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfb5ef25c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe05b924c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x17e2ec4f89b)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x111e1c268)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2022043c871) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x106605262)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12a824)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb355f2bc)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11f637270)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d439835) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x85)) (.fork (leaf 0x1be27c4b81f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf75e725a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2444788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdcdb2362)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e440879)) (.fork (leaf 0x1da2b45282d) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x1348b8)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1ec3585b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcf597242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622a453889) (leaf 0x152874))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e2644b893) (leaf 0x148860))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe7dc838e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc728e3)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x10616f) (leaf 0x11b62f26e)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21dc39857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758730c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfe5f525e)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe35bf24e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1de3ac578ab)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x114e2226a)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x18628c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd65a5348)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62bc558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x109e0c416)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12b826)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11b806)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x12363f272)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba56d236)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3ac678af)) (.fork (leaf 0x11e23445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd95ab248)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x10c611266)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xca58d240)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1322240c809)) (.fork (leaf 0x1111a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xffdf83ee)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x128820)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c678c7)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x116e2626c)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x5d03a)) (.fork (leaf 0x14227c4c821) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12e8ac)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e23c4580f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdf5b736c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3545a895)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x11161b268)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd1d9c336)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe619431823) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149862))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xeadce252)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb255d2b8)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11e635270)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 4 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023f470881)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x108159) (leaf 0x12d82a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2b44888d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdc5b1360)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2b45282d) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10e615428)) (leaf 0x1be3746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x104147) (leaf 0xce595242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x102dfe3fa)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe75c738c)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1d239c728e3)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11a62d26e)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ea1d432855) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc6d8623e)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfcdf23e2)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e634c59873)) (.fork (leaf 0x16224447889) (leaf 0x14585a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe2dbe24e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x17a2ec568ab)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x11462126a)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23bc758af)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd5da4246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10960b414)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722644b889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee5d53a8)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb6565234)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x12263d272)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbd5732e4)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023fc778df)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de39c6786f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdb5af24a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10d613424)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e434859) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x101dfc260)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe65c5388)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1be36c678cb)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11862926c)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d432855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc4d82302)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x79072)) (.fork (leaf 0x15629c51883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xfbdf025c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe0dba24c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17e2dc578a7)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13583a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x20220438841) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x123896)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x107607262)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x114197) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb4561234)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x139842)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1d439855) (leaf 0x12be50278))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x87)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf85e925a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdd5b3364)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc4087f)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x110619268)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x122894)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1722c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x103e003fe)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x10e1f5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1298a2)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc738e3)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11c63126e)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc8589310)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12620c09803)) (.fork (leaf 0x1ca29451825) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfedf63ea)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a228448889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe3dc024e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11562326a)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de3ac738af)) (.fork (leaf 0x15224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10314b) (leaf 0x124898)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1568fc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10a60d418)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf05d9256)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb8569236)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x13a8c4)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x115622084548aab103c497455187fe17a429c85328a9f234445d454b8aa616ca2a3c30506020fc22a2c5670a2915064658873121514d6004888911ce244a297c92f118e238429745318e12271c386452f917e24ba296c80d101e0f92295c7190e260fca28ec7810f0a0fca28ac553101e14ca27fc5bd136216da27ec105020e0fc227dc8db11a2104a27cc445081513de397873307c913d620584f385720adc1f144f18e1624aa156c2af055a0f8a244c72d091113be6c68d9c88e311c45fd44ed88e22fe2275c47117ed13a62388bf489cf11c45f940f181e22c52272c0f1162513860788b1089bf03c458744dd81e22c32226c44d160d136e2268b0489af113458144cd889a2c02264c44d15fd113e2278ae8898f113c57344c5889e2b92261c44f15c513062278ae0897f11f454344bd88fa2a1225dc47d150512e623e8a80896f11bc532447588ea295225ac47514a511de23b8a46890311dc522446b946e12042358a288967120451244b19236135a12ac91d04a9050e48e814280ab247402a449f8f6a273c3dc449791d61aac413448d9242023c1a980f689171d0c244c7d30f65121e2de89a50b75121615a83e2890715342dd447f87f6133c39c84ca88f303ec4904473981a303c129c6ad04a624aa238cbef00022fc201dc92101ee00ec07e446d80e601ba229c81110260f92228c2a30602093417c409381262492227cadd07fe2b7a226cafb0ab22bf211acaeb12d62bb2078cb09083e2c2a073cab101ce2aca005c00b15862ac45598235001611ec23e8ac301e229dc5438a9900162b145508aaa846b2a2c4b18a8c81e32acc5588a6d12ba29ba005c48301e211f4544847b14f611e4535847514b608d4227845108a611b4226800b1b3636644f5400b801627e2226c44d140d11b62388a1088a711b450f445188a628ba227c44f147d08d62398a4c81e311f423d846f08ea11dc54e8a9f15162a345438a7714f229b45378a6714aa291c078846b08a2289c5148a23142e08d450a40f1946e28c451980f108fd120e5508aae8903120450983f9142912062288a1688ff1454490447d94fa106c53f447b88de11e4534446f88f611f4237846b08a228e451d8a33144e28a45118a170466285223ec477149111ee23a8a5688f311e423b8473149511e623a8a5888ef29040018a4288eb293c1fd8a5088e7113c2378a3c889f114c2278a2c88a711b42298a1c88db11c42368a0e88e311c42398d991b2e27a2239c00b13ed11c62268a0488df113c2358a2a889f114c2278a1a88a711b42298a0c88db11b42378d971b2a279a237c00b13e911b62268a0288d7113c2288a18889f114c2278a0a88a7114c2358d951b262792235c00b13e5114e2268a0088a3113c504845108a636446c789e088a7002c4f74451889a27f2227c44f08a2364c6c889e288a3002c4f8444f93fe113648e89fa801724644f640098012267c005444b8012267400544418012266c005443d80122664005442f8012264c0054007801226040054005800a252c003441f800a2524003441b800a251c0034003800a251400340018002250c00143ff8002250400143fb800224fc00143f9800224f400143f3923e246c49b43f1923a246449a43e59236247c49943e39232247449843e19222002a1efc90f00150f4e486800a879f2424005438f91fe002a1c2c8fd00150dc647d800a86a3227400543479136002a1a1c89900150c3e44b800a86131fbc00542ef8fda002a176c7eb00150b9e359800685cb1ac400342df8d5e001a16dc68900150b0e2b080068583156c00342bf8a62000a136c4fd000d09ae27d800684d313e4003426789ea001a132c4f3000d098e264800284c3131c001425f897e001a12ec4bd000d096e25d8006847312dc0034237896a001a11ac489000508ce24380028463001c2428004845f001c24180048457001c24080048453001c23f8004844f001c23e8004844b000c23d80008447000c23c8000843b000c23b8000842f000c23a80008427000c239800083ff000c238800083fb0024237800a83f70024236800a83f3114400441f787ca00220fac3e3001107461f0800883770f7c00441b384da00120d8c26b0009067e13480048333099c002418f84ca00120c5c2630009060e13080048303097c002416384ba00120acc25b0009055e11c800082ab08dc0004153846a00020a8c2330001053e1188000829b08bc000414b845600220a4c2290011051e113800882770894004412182b2001208fc157000904760aa80048237054c002411982a20012074c14f0009033e0a68004814f052c00240a582920012051c1470009028608e8000813f046c000409d8232000204dc0a7000902660528004812f028c002409581420012048c09f0009020604e800480d7026c002406981320012033c0970009019604a800480c701ac002406180d2001202fc06700090176032800480b7018c002405980c20012020c05f000900f602e80048077016c002402f80b20012016c02f000100ae0168000805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x24a2410c44b12151bae3758928851b0a344954283850624aa40ec8bf125d205e0048912902b22e449746538ca6249a3ffc8c1125d1ff645e892e8f5722ec49740f981f2248207bc0f712411036206892e8a4b1494490452387f6132a290c5211241131629189208977193c49344998c96249a234c00908d100e601c89290932248a23bc4c509762b445698ac9158e2a84086892115622adc55284771516142c54644bb89762ac43d58aa1154a11dc54580b1151909c6493864d137219420bac175124502e6138827707c502de05c80b707c51fc63d989cb0f711fbe4908219009203da3f6cb4b0b8e2d323f5c36307c503f607e8920891f0fe435e84a9091d120e2df84828fd313fc16085c307e51f9e43f87e590ae273442847578eae28d225dc4bb157510962128d608fbb10946af47ab89762af23a3c74714c11c9e3938a708f4f05940b384848f432494047821903b51e7e42888550c561b842474797838625b40e347658d3a1d923c5cd3b110234f23c4cca50f0e329a28fc4b706b2147c07c47818ba606741f9800507e11df65ea84b717a51de65d48b8d17091d76631871b18c91d6e06c896101ad19ee33b864a8bf7142432543d787ae223c49545839196231c49d457b8f061dfc49d453f917a1cc44964513924a079c0f144bd87aa05841de44b78cf6249a23ec5fb125d11ee09c863e88df14ec29f8923040e00d40ba4289851224aa227c5870b120f92226c3f9091d08d62c1857b07c9040639c873507c903c6490847912b60402073c30305fe24e2072cc63053e319205dc7b713a21eca005c2350eb603c4226847515f2113c25e84b7001611bc23d847d15b22b1c56d8a8b154203945458ac701762972072ca6514f2039c5468a8b15922b1c5368a6f01ca144c49040e7950e29d45428a9b1556039c55f44b7896e2a545508aa8897b2a8425e8aab1582002c56d475b8b162c8a11acb37166a1d6c5928235164d1d6e23a8af509b61394263c58b164111d6263875b09762b0423a84bd15591d6e56b84bb15762ac45598ad51592259456344bb88ea2a84554447788d62a4223ac46b096e2a5a235c4bb0eb61d7423a84770eae11aa3aec74714c51d6e3938a728eaf1d5c4908a33095a28c23abca3100a628ca3aacbe1000e2f8a3a9cc1b000a30723a8cc290dae30aa3a7c74f124233441ac8cce8e9f333c1aa8cd08bdf34c431e8d32884b17bc6ae84251ab517be2f7892e8e9335f42258d7e897f36140048d86897b12dc54d84bf0e4e11ec53b44b7897a1d243a384b68e931c9c53a474794ba01fc52f458b962e249c2c58b1883b7076c492472b8abe0f9436487b28e4f29b40498a6e8e4731746378c7118c6319462b898918991c86128827104751c7e49787370d69134626784d1125a108419d8241059d1c762ac809303b51c5e38d89288e2b152c1f24713925a1c4c4e987628e271d6c49642c18b660b042db470d924a19d4385c08707e11c1e0ce81728e0324bc45c89d3117d1216158848483cb079449246fd813602540e046f990a626ec42c4411882224ba37bc6770a411bc649788eb100a22e2374c2f103020bda372c7fd0ffe0f92368c92b06a6012c14145778aee249a365c1a103460f8a35ac8cd0fea2302359c6630416248a358c1e90262071a216c42d03da070a357c1a300dd1ab636586d107c91a961e2836106f51a8e1b5836907c51a5e1e083c712711a2e4958289051a25441aa89208d131c8439583f28d0f24b434e87c30e6e233434142679242148c13385208d071d74496468188420d7c20b467f83d2078a33ac1db03c2029c339c1eb07e119c603e80d88cd7344c41e8d148cd3147417986678f1a1e441f94643901621422e7c78d0f161e441f985cf127518fe0e08953038918f643589288c7304cc2d445f5854a17d2257c7cf0fb224ea029c053095e24aa2f5c4450bd518de3a6850d0f6518d605283f08abf1d342af46338d7e0f92317c74b0c5d18c66b184471ac918be35f87b48bdf356c6ae85ef11a624b2316c697086a0b3a315c809100e0f9230ec7dd0c3918a65a88b668c4f2e640f78b9a8acf159c2a546258fb61ef207fc0ff1241188e3b2892c8c431aac4468592885710ac0e2461f8a7614ca30ec6831225186e2a988268c33351421e8d468c2f0d7c20a4307994a0c1c65346158202248207dc92112b203ea309cc811921184666d842f19b9183e443885a8c07359c301460d8846103a305c98d082518261af840c84b30f7412c428792560f541434441888235c2301c4411add17162e2892c8c0320dc41a893a86ab1f941aa892a8bff159c2a985508bfb239c470893a8bf710544bd840a8beb108420745f3884e069420845f18bc214ca2e2c2d313060b522e0c88710a916be2b4866d0b8216ea2d6c5c10b8a24ea2d2c9230b5a16bc2d245ef9ab610dc6ae45ed8e1e269438645eb834a105a220cd6b088235b22efc8690d7615d442a45dd8bf217dc1f245d58e9217522edc9290e2e21b437445d98d72158a2ebc56d10b517563a383e48b7b1f6c3db45b58b6626d42da45a38e2a1c5c49d45a19246168c4da85a08b63238c474893a8b530dfc4c183808b2724ac38389c90e09163e49385750ca515c629684968ac71d0c3e987ba8ac319dc327455f8e960f922aec8690ada156e44385578d762152145c28b1255)) (q (ReplayFast.packedGroup 6 0x37a483c445088e2052482c69509a5079649281e312be079221bc4370f55240e34c84d28fd70d843f54671840e19c2480c035016a057c01845f38be624ba47fc92f088a102c47ec1af035a0f8a47dc66f0cae194247cc141085d23de0c4818d07e123d603e82ce906f0234038883691e7248c103812b02e923be28085228f970d143e5892c91db09e413d83e291cb00e43e387c301b2237e03e892c9093200440183e48f8f1f1c49448478f8624a234fc69f125120f66578cb1060e32646418c88848709041218665925a1f0c341459f924e15a432d86528b1b249c2be850f093115062cf858d0ca5112e3e2844b0cca15023c7c0e112aa036a3c0c07901b91c8668b87208efb33d4684475799ea3412275cceb198e13aa3aacca919711d4e6438c9a8ea3321c64b474998ce31ea3a3cc3d18a51c3e61e8c588d1b1d543a84685973e2eca325cb9f1771162e2c58b888c332dd45c444d989b22d9a260c4c1168517c65958b428bdf130459e44e796562cf226bc4b90efa31a225cc4730ea63152239c4730972135c2738c0488e711cc61f44b98bde12e44248bca8bdf17bc4238bb48bdf17bc41e8ba08bdf162c3c78b8a8b17162c3ab8b768b1713643a48b6889bb000449586a70e1e1b6434644d988da162c5a9446d8982137459f42ad87f6004c156846c898313242608b2c896717340ca878088cb249c2be86770a0a192a224c5790ff20ffc2a9853d0be10f7634284d880af0f7402b41458892051212bc46504ad0886232822088d711ac55b84b30e8e2b3a264c46b0992186455c44258bde1092431c5ef10c5212e425886291bb344469148db9a1e348a469cd111a4122fe6878d20917b33c468048b999e233fa458ccbf0bd122a66518cb4913b328465a489b994632ca44ccca11965225e6408c92912b317c639489398c231ca448cc6118e9223e2748c4888e32efc2384885978211c2440cb95175521ee5cb8bac8017002c5af486d80162d72235c86d08d62a4a436ca8f154d12fe6ba84be89cb35cc25f44db9aea35e2263cd731af111d623a8b46896b11d45a2400b88ea002c5a44477896a2cba23ac86d098e139426d847708ea2bda436c4b5166521ae25a8b30897f35dc25f44419ad21102212cd590849218e6ab84248fbb35543ee484d9aa61f722f7cd2f0bdd212e69685ee8e4f34ac393474f9a521c9a390cd270e4117a666685e889db332c2764611999218443a78cd48c231844670477d98a21d4e2398c3a89d3302c27444e19812138226fcc0709bd1d4660184d688e7139c3a88753180211cc60847538ea6307a3a8c751185911c65e88470899b2f3c26644c3979a130a3aacbc90971139e42484e70eaa2f1c3be8bd68eab1d545f248499762211e5ce883d970e1e3e5b9875796ca1d265a7858b967613762608b2889932b3425944c18e8e162c26e84c915de2b2c260458b8b162c6a3a3cab50c332a3c551448194461202277ca21090112fe27784bf0e92360a25fc4bf1b1513be27786190e92360230cc4bf1b1117be30c8d430bde34e230cc6191a991c9e3938d410bde34da393c6191a951c863908d3f0bde34d2390c6191a9117a62f4874f19b117a63088ce489db13b43a78cd689db184467144eb89d61d3c66944eb8c22337a274c4e909d611cc60c44eb8ea6309a274c7511869138627084e908e6305a274c753184913863a88c3289bf137c2708473182913863a98c2289bf1d4461844d789ae137c2398c1289bf1d4c61044d78ea230ba238c47109ae1df45ef44d78eaa2fb2266c4ed099a1df45ee44cd8eaa2faa261c4eb09861df45ed44c38eaa2fa225cc4e909721df45ec44b98eaa2f9a25ac4b509c211dc57984d6896b162c58f44b38966137c26684c315e112ce2c58b1c890312e43938747096a1204259875686b3200c29e85e904590d561aa83591241173e3c785ce8a7f108c21c84350a7d19d633a892489eb24bc22284f48d5f0fec04486ae82470ffc0b481410245134e00086c90d4e1a32265c3fb09a6132a037c3fb00e201ba2fdc9270cee17ea268c0010e410af615e84d090770fec055808900dd20e62fd89268c2f24bc21086168beb17d4497461f87fe187a41bc3fb0d5d1ad635a892e8cff249409f867e809b0124025804d1256221c2d940098012244a30ec0090c391886310892a843f12dc10f42bb925e0aec27c451587fe14522a2c3ff0a8911fe28685e308fd019e033809905e920d617d895b05e920ce3da89ad0f75104e0c581b106fd103e49784131322103a07dc0fb01fd17fe40785fe8bdb17b4495464f8c9e249a054c41b015120b6209892e8817102c4974415882a24ba167c2cf12591f66000868c8e0b1c1449544678896119a328c651124d193632689268ec71d8c496475f8ebe24b229ac7d90a69050e2ac81428477000411d47618ec224b2377c6ef12511bb637689288a6314c449548298e1e24aa384c709125510be1ff8122859b0b3449642d185a224b2169c2d312590b5e16b892c86bb10bc1ae42d585aa24b22b2c41f0ac914ce1fd806e80630fe4018415b883e056a1f3c43d07cd05f60be892282ef05dc491406d800601b20b9c173124505e60bc892282f705ec491422d87fe14ca0efc1df124907860f0892483bb07744924007800e08b20f1c1e312490a16142892a8b4f169c49146e78dce) (q (ReplayFast.packedGroup 6 0x1f4493845708ba0fac1fe83f508060e741e28923022610bc1818a6903fa04ec52b86510a2214244908a3714ce08544924a67924e03c42b486530cc6049c533878e94d30efc0734a67805e151a52bc4b70cee2484289ca57124904ee2f289250a26079c09d81c294cb08644924113813a29941e2892314b2151c493865b0bca0efc0894a65838206fc0a483bf01cd298e49388b70abe15cc3264a61924e297e2b4825894bb24145294a5b87ca14b435486bf0fb12426288890894b304f44924a4f949e151a52bc08f03b5295628889af01c1044e073811304e2195649385110a12039c52a8927005e1e3c0a4813b0ad224940d6844503c2023c49086770a12195252ac0f1096e167a529c92b05120a3434589510fe229462848920949f04f44924a4d8b1a0f92525c1250a8d29263fa8a4791d6230a4d7c509135d291609c817882ef196c32f8176948703c409d80e692c7143c2af450b948200ec37483f0816302c428589208bab23ac2ea88c28a07140c4b14a419242041404280fc947f2d2c5a68195033a0fc251ec353011e0bc2074c17501d205da51dc1bf0232070a51cc4ab098928de084810b127128d60d983f0928719dc4a14609925e1084304434586760d143dd86b91251132623584c9021a2ac2502c5050ae62806252891c933f12dc0f142cd925a0b344c582ce933b109c16748b18fb614243d9456181f6254c18cc7c706aa0c643dd42598a12158202bc41f07e5015602b825900aa004412a45ef9092243226cc24714021f62240c99f1672120455085ef0c5227f426c478b933a22c2275ca05133a13aa390c78b0e4118464ce861090d7267c435468d93361a32239c99f133612042398c5889bf266c26f44e193361382447c99b111d12d64cf84b488ef267c23b44c18902267c2604475933e11d225cc99f1336120425c458b933e12042c544d78902267c4cd84d718f528ce240899f0bdd28c64cf848109b111b64cf848108d913264cf8481099111ae4cf848108d5212e3c5884a884b1e2c21248638f16218a393c78b0e4d1d3e3c5874e917b281445e48b9940a22e2276c99d09d917a64ce8cc10bd128be5028cec945b281467742478d3e091c4964a2b820e00dc0704a298a061d343d94a2782ea016c0bd467b8cf6249a512c92d07ca1cfc34986829447189c5d349c581be253406e49a38d4e268a3afc75f138a1d8239fc73d0e7e0f92510c921015e03f250fc18f07e11716496833b0b8913be4968c85060e13ba50ec481133e11b43f686289437081c06c4a198d9e285e3e987bc942b01f403f868294271b14508c7c30f69254e06d895301bd283e03b81eb038d274621a89d0941b313c6388a0b98ae30dc62048dd8f1634344e988dd10c61d3c504c441109a180c5014a018d6e1af41f2486d90c22162005c99f10da282459c8a071402002a504c4b50015281e0c88b24940b339c4058ce8933f2bac09c8aec9337266c4cf892c933b26744944a039af612fa500c47708e927fe28384a3123927f63f68b2693f7248c01a83c513f304dc0ba49f7916622b44134043808600cc018496b8f8e0cec419471992561c644b5493f939624fc1f849f5925613c4160852a93e70d543eb82fa905f141c251844c8d1f1a3c35087d8821b2b240868ac685cf0b9c41749f18092013c49087db125527be19d833493db034406482ce93d7012c4f349e9910e1c124f3c0350061279629282370a4126f643089bc93c721a42eb435190ea0d4441842e785ce209a4f0c11f07e1264e4c986ee93b70a541f849d780e620ea474c3bf1271002647480088b7f16fc1f949d39a3e340c68346918d221f624e8c07d136d11566838d18885310a422a44ef99123264655446b954211aa240c4ef007212024e7cc4118ad019e06e80d900ce01641f849cd81ba016406c49cb925a01e418285c483232d2c0c88b4c939332941898ca6938f248c1f888f7006e25024bfc97f12550b0e2a6882f058616ea4e1ccf71a0d2466490808f01ed0926496869f123209224dec8690c7a220c49149bb84a60bea4dbc137037d26d62118416936703fc37484fc935f041c49049ad9022268a333cca50cce329a132c26904ca1d82441c137070100264418008935321a442949a58c4609ac34149a38d261f624d0c0830151267e5fe824717fd267666187cb1989266e5fe869f17fd266601c80da932726843764991895624824c6cac9158e044408b83f0930708b41f24981993a32ba433c04f1201217e42f8867127525fe355887d105115b6434856d10fe21524bdcb79171925ae49584a1110e13c24b2c49307c91246248844c84b71b9c12d86ee897b0f1425e496389c6148a4aec7a10ab2209a4a5c40b088a24924a4c0b3016a0f8a4a3c1df12de07824a2c3e5126611324a1c65b0ad2195221bc421086d2506491817712d205f249fc92d048a0c0416b493d8bf215bc48e85dc88fb24bc222847c926f160424c4935925e11142f94651893226dc32841e5924a07a409f81e4926715f42bc83e4926305941f1462d8c5a24b248fc34d015e0cd22b7c5730ade0f9248ec4930899246e01a8670906f0ad40598836922f15fc4438850922b24940f5808703bd244e49684cf11b2243a488c56f0c3d243e496869d0cc91fe63fb87f907c9243634a87d892171a4c26949038fee240a484c05b00be) (ReplayFast.packedGroup 6 0xb4a13fc21703fe001c231892707ea100c20083eb07fa09fc003846307d6100445b890b00fa24a450986c50cc60b4a485c92d142624a213fc90b124615bc326890f0e6e09fa1bbc21703fe0ddc493490f925a01f4539490b82ca04ac217855904fe1d0c456882b04a620d4232892084ff0ffc49388c311d615f433d8921124a023c13f82f706a624aa484c051050d198e3e387b48cab094c28fc831136220aa13fc1ff04aa1b3c3d988b106aa2484033c08f05ed001e2318927000e019c13f851f0bba24b439b8a131251147e331827f00ce118c003892d0e6e0ffc49383eb07fa0fd420189290fe2284c3e183e5093e195432884b70a3e208c05085770c9a066c0ed89090a25147e492892d0f861cdc138890b11a2066c48984cf0d06147c491490b824e144c1f8807f031e06cc343837c9213024c26548239256249c217819b0cee249431f892103a6041c5384655925a1cdc4918165085e150c31f80a714ba081c32a807f119a243a2a1c92d0f861cdc46885428e57011c07d466380ce0fd42018663124e194404e8a568cc704ac491465f811e248232ac923078a289c50f837a8a87244c26786830a3f0f1434f837a8a231f0c4944497808e0fc21bbc65b0ade1932174c5e511a2230a170c003053f0c341f8427f8da6019c2318007125a1cdc3da87c31251019e2318007125a249c287850d08020fd4284892107fe0f9439b89290d7e1f0c03387ba84af1a4c4944127824e07a431f41bb8ad2248a0bbc08f1249044e00183f280cf1a4c35f87370a5a242c3ec892b0eea094c02dca3d1249001e22b845d07d60ff41fa840300fa044c03383a702ee24a4493850f07fe14341f289630d7e095c04e8a69149e26bc0dd81fd000e14440a482e106322732003c1c10bca001c10286551245001e49389af144e29542cf805b000d06ee0dd884901ce0f34482892a83770e040dd80e684af249c2178257124e143c1ff850d07ca1afc284851112c626bc13f89270a12248414f427f94aa2734017831901f6249212bca4b1246151c52c81190bca29ba0bbc067074e044c03e846308ae11741f583fd07ea100c200892904ae09fc0cd8923006e05da13fc2e9003a006c1eb89270ab202740df81c10d6609c445a88af116e24943f881d306aa2974413892304a615a453082f10976248424b84fd04fe147a174c12f085d095e493825705d2249c138819b0cbe248c533866285d329642a34007896e001a171c6a90fb10b864d785090a2205240a38a55005e11e214fc1b503c509fe023892a84fb233c46142578bca29642a3425589161f4c367872a82ef249c491819714ba17940bb8270813f127c4954067822601f4231845708ba0fac1fe83f50806100404f83b51252027c2a1892310460b8c2a386d707fe249c12a89630a1e14341f2827d0a1224842a389af0a1a143c288830110e21a542f7825304ae242403380df007200bc02e86e714861f0c1f38377059909f613f82c5048e142449089af0a1a143c28880df005e017429684d30fb224ac129827c84ff04bc1bd42558a86248c4118547124e095408389210ad229cc12c4255813e150c491882305c6151c18086d707fe249c5398a630f660d5412a8a611242023c492425584aa0bc213ec3530509095e3e383190f761bbc37a892b008e0a7c142425587fe249c5398a6305c2094c36b89270f6a1f1c3e182cd048e095433b895884ab1b5c3d98253002e003c49082e9008e09f413f825704a90ba649089270a3e19442f2856905d129ce32d812f0a25256649386510bf222d42f287d90ade0ba625d812f0a250b8e2a386d7124e1d0c16e82e31252256417482dd0a2214244d7892101fe011c02986211255256624587b50f6624ac3e387d71242011c142805d05361d6c10180e68c431f4c3104801900215820f1c92503c625640ef4a71808e147a537c99f0b3d208e4118a59824e10bc05381c09047249c2f28a5914ae167a2a1c09f0dae2974538819714e600dc49385e507fe02740bc819b12c6143c2868a6f07ca14b4162892906f6233c2a186950bde21c441188c294e704b42174a719496151c2178a589047208c40d4a6f8a2226bc4e24a5d8256243610381be8cc7292c21745618d7e243204fc9270ac229745388165013e248c2c0819b037e198c5308a6f097529c62b08a5d025e10ba537c13b1241066e49385e50cb609c20cbc1970336039a535c87f0b1d29764938a6f14d6196c52e4a6f813a249c0df86b314ba081c4914a6b924e1794533865f04e1297649385750c9a22d443f89290b1f1b0c4f1456187fe249c287850d07ca158404e88110da6163c2f281bf040e248c43f89e31251163e04e80a10b1e2974493850f07fe14341f286d3102215d4494887f14d92976491894d040a05e407380a50336151a2c7c92714d2142449085110602299c52c858f0a8e13f425b8a6b14a91586493850f07fe14341f28509124214444b18a6f02ca027c4918581027629c44908301116a17940e0892503d2151c27e89290d7e297449083f109fa0174020856094bb29cc35f890d04a62972539c37b048e0b143ec80df09a6094c017828894e3167c3298663037d29be097842e94db21a442d4a6b805e03c2533c0a1013a299a534c0a1013a249c289865b0cbe299e513817b014a151a289c20f037d04ee25b85128227)))) (q (q (ReplayFast.packedGroup 6 0x291e2368a310c52064459c4a4389fa0372517c92101fa254430a406580ca01a40e14a1f995618465178cbb0c21251e0108019097612dc33a808312491ace04a86b28b87251c4924097812a026c0e140818102025c0e145bf8b8616fa4d8c04b05151ace493809b00d6070c35989ba9087008400f80190ce6210a4c6c021003e26324c4ca0d093e1f0c4d8475592561d74494429d98c62624632429985320a7449c47178e2e0a7449544eb8eaa13aa506c73b1419284605d8a0d854a24b24ddc4bb096e07824d8c2a5125918ce3628632934324bc206898f1059261649587db09561c224b0c50f0a1a18aa290c9210fb6148248dc58710122142485c19f07e123ce0df8091038923a65c68ba291bf10d403e81c889932a8426447238e462832452c037031a05fa437c4530da61f62421c4fd134119ce0f4867290570cec05a891a90471d043a283e48f9b249c1f285dd0a1a126238ec5090e391dde1e188e88ee71f0c39b8a130c5e0f923b5c2a5088a1a0238ec7430fae1fc2300c8eb0d69175639b8a108a870d543ed803a87fb15ac24743e1841e096612c892687bf14b4523438f8f86237a02ec05d00c2035a1bbc24105da1e3a187c08b0a650bb605580ad07c5044e1c883f11086044a105ca2d19f503060478126800f001c231892707d60fd420184011252261410580c1121604ac49140c19252150c176820b08020fd41fe83eb08c6249c00389850182100c18789290416030400383ff08c60fac1fe83f5080610042ea8737125a0e3c1ff855f124e24a44c2837712460594217896107fe157c2ac86c50e86229449387b706aa0bdc17d825313ee0f7c3b589210fa223ec4118600871f01f42898a5d14c6248a187c86f11e61fc41aa83ff124e194425b83e104e229cc32c8661105601fc4968a1307ca148c04982f70f9a1ddc3b988c3124a0e3c38e893b061e209a479c92302ca0f141c0839107260fc401b88f29217027449386510cee04ec490486f87fe249c39b892d1062242c531882b80fa29ca411c65d10de20823b5c08f12491756176820b08020fac231800707fe1dac1058463124e150c20083f507d6001c4c280c10806175446788cd11be144c13845d58baa1fc23b5c3e50d8a25843da45d591860f4c0ff835507fe249c2ea82f7124a024c0478523124201fc13887d10a26197432b86008a871fd4200840307ea0ff41f58463124e001c4c2820b05da22cc41583ff0d8a0f9409788a30ed6248c1e2837b07020664411890b0a8520ae1058463116610041f5800712c21ed2176c20b08020fac231800712c218ba105c9270a1a0ffc28783e50d7e1424490840107ea0fac003820b12c60bb4415892685db0bb43ec4985916a22dc4b089590a12143c10589210bba1afc17687d892c31f0c46f857692b318bc3da86c50bb9255603e8686921f143c28683e4906324b412287b89057143c286852c8ed722d445988a3000e118c49383eb07ea100c200882b124e14343f8827106aa29cc03e807f125a1d7c29180930ed60bda415c82b0a1e14b2415c3ff124e09c4539807d00fe24b43e18a1314491a7e03e807f0cc9195607b896101f115de3e387c305a5132e493850f06ed030640280c087af171c27f40c188020fd41f58927000e0ffc06089630a122484287850d04160ffc1f282ed0da61f621cec3d711d620c2176c6a904ff094c41a420b8a1e0ffc28683e5048e095c3dc412785ee261417a40c1825e049c17680c107fe09fc2af8007124e0fac1fe83f50806100410583ff0abe249c1f583fd07ea100c200839d0aee066c34f88af0bba132c32a82fa8d3f193448785130d3e26c450a439d87fe249c2178559124a066c1ce863e8417248c0b2842f1046179446188eb05f60564138820b078a18d60bd8a270c69208e4918a5d00fa01fc49689290d3e1992288c6c91161132e354851e824f0bb4060846304fe001c1f583fd07ea100c200812f024e24a21cec1d305ee23ac2ea882b12261772093c92707fe157c3dc84cb03361fc43e1862f093e17744618651024e14441ce857706f6193434e89548a2324ac47588230a21255650a85128a230bec12783f089971ee41ff855f124e248c28889290c5e17741f288c311d60bdc13880930416132c23f81be8f7324b416b895505a10bb61ff846304fe157c1aa87f11251049e093892481830ffc231827f0abe001c22b845d07d60ff42018401114e290c06083550fe224a2060c95911a22334097863f143e249c4ac869f07fe157c06088d1025e01f4289827081832344097863f118a232432884b704e215a433d86790cda29cc490892500fe049c0f681e713621ee424f871312560bb449d843d146e24e44dd835d018224a407e862f0126132c1f24a1f924605941e28207085e0e0451380a7143d290e20183eb08020ff42318927000e09fc453895911a22334097863f113e0ffc2af837b06fa24a41ce839b072a0f1409087f10f8610bc491849f0ab21944415882307e2094c0d88a52943f06641f849bb83160a5c1f849b18f8624a24acc92d136225541688959119e09140cd890a936324b403e82d292b3249c52e892314e609c2489c6a91375242e4918165078a04b42d4842f019e0fc4513820b04e109fe003846307d6100413f88a5121609fc4528463142624a2485c92d12521b143da87c700fa) (q (ReplayFast.packedGroup 6 0x2a2c4cd8472912f2a6444b46139532184a260ca8b0981162e5458b0d0b1528ce5458a3294632a2c5868a3088db2a2c236446b951611aa314cb0d0c51002e586800b16de2e02220c6310881180e3188602967b2a6463e4b3b961a2db259bcb0d16d52cd654c8c7e9667014c07d4b3190fe1fec430857f10b52cbe21c84230f552cb62bf88610ff61aec3074b2b900a23ac3ff86b508720dea522c44f10b5052e29c8139029629123f0c92b0fc21294382414b829605d221dc92f083210ec20a4b29807e00c24bec92f082a25f42064b23825a10ba590c13708460dea26bc13d085d12e65868a99151612e43a4829d09ad2826318886314112c7e4308928963b233403e892c96371f6c58cc6cd0f6d2c5e40287e68c97192c2614b158fb62a5a589c92f119e298251cca971251242e49087db147102660d9812107e1018604c806112152c4649486c30df12c3e34e8ae2824b04942174a63925e1cdc5314ab7826e2ada14ecc4d053a313a318c63112491de65c98778921324244954437884224bc21c843713be1ff20f9c1f3124923e609688f8961b2d840d38b62944724945c28b911445069e0d38924932b24bc4ca840a92db0e0c4b6837e961719cc3cb4b0980be0fc256accab15a92c1e2228ae8960b082c68546c98d921b3c1f24b03925e0d7c580c92f088a17d257fc57f0fcd24c60b3893095fb1a143464afb8ea213aa57cc4a909e1257e17c895f05f50b662a382a505b123a65b8862716f223a2507c137141d2bde1af84231105283e1038a0e95eb2a2c4908ab3021a11b2579c4450f412bc60978122951b24ac1ea8273050513262648a8b951602c45464aef96f62e3455a471189561f843884aed9436316a304c42106be18244be841491070f1444146c78d821b1c1f24aeb826e2a422f9c445054a109c2aa89970be52ba61af8463056626d24cac99508212b9e2f085e307c92b961af8a7295c724b43e186228ad71b142b54ae18b0e08b202bc30d0f1a015a56fc923006e00f40b94ac3820e2b0a56ec80515ad2b6e49385e504e12b662618ba3176d2b5e48b8926864302c43e38321093d0a8e15183e295ab184467b498b85e2262c17946ed80721bb2567cacf10292b4e096837a812b0b3c04a82d68987266c261468d93361a32266c99b099922164cd888488e3266c23844b9933612e226bc99b09ad2b4649688d10d052b3e4e087fe80af015c1f84acd85462b2e126823a958b13cc2aa4ac3806e1e3a154c2a90e7624b2560c9270af217ea0ecc1d903a61e5a55fc2fb00d60bc2391cc5d0e45291629c8a448a9f24bc39b854e957b24bc3a18814957706ac15c808b00dd280e6448c9f1152293c45f884b0882280c301884d0e9e3474685820b09da32bc41e8ab98f12325255bc435037d0b06255867705812ad63138ba295631b3c2548704952f1f0c35c87ba93b7344c68a8845152d03966318c6501ca276a524c8cd14912abe4ac85f7121d2ab632c8661127515c62a9857095571f0c4944255842607fc2878254928717944a14aa980ee038a553c11b07051ace359884380ee210a517c1ed03ce24e2041c083145d2a9636187c3106525461078652851324ac14689510511195e32b866d0ca52a8e42e887710b5115667b84548d13318c3448c64953f1b0c2ea4a9d8a1a113a244c6cd09112a6e047834d05e1266e5e2820f178511d64cd847512ee2d0223ac47516b125de5a58b4d12ee2ce254ccc7918ee0aa439d892c952f344c0898d14952b21244c14a938872233416945299256093c17d819f0515149e293852907e50a5638d829512552a4603e8207037e2a3e4bc81bc91cb248c01c820702f91bae49486eb11ca1bba331c33b0cc52a263e187c70aee063c16744918d8a1242543c6c30fe621fc430885a950b059c4d142ad85da0ab2280c5010a0a0f92541c92b00a20d3c14140818102025c03280a8950324841a6803a94ff2c9c2f8892316aa2d5c0c88b3909cd29f634981010fb1175e6558cad0f1232543a845b5910e175a256c87f0b69014e2568053124129ee129828294f301f40df4a7785521cdc49644a7894e12941414a75925a0b544ab82d694e724bc21189a090f721ec5c88b84945b1f0c39b87bc8acf22342b348bd8022005c242825106960bc245cc0b10c991ca66318c650e5224a23c5c78b117917a62f488bc89bf17a445c44c38986137a25ac4b516b1266e23a8b5a917b28b445e44e9945a33f2270c4e1133613a46254a7189c2311a50dc4e11889179e2f385750cb619324ffc10705da037a2f7c2230bdd278e43f880513c527ae39b82e891eb24b421a88f48ad715ac4ff40f381e60094075878e934702b44f544958926125450d89228d6f1adc4d149ad8d8226b2316c6930c59252e2f2892f0bce252a47dc8fb124d22ee49788cd0fea22ea482c7f712090ab600682ac9497012452545038e8a140a400c74b10010ff624983fc82270e4c08947df86c20a8c12084d08ebf1d7c49640098fbe0022328c651124d240e39a8902896301fc25845f190d617c2537c2a305f929a6490808301f91b5636a86d307c9299e47587fe94c723443fe4a618bca1eaa52ec69d125113b665e84ec94b31fec46687fe94af201449742e785ce0fca46bc8d71041294e1b2836707c5253e49080fd129e03fa527c78b1171292e056815f13cd) (ReplayFast.packedGroup 6 0xbca59bc2a501ce0bda595c44916552cd63e98a969657240c487494f993e32ba1aec34d011e253a19bc33706b929f63878b6f167a1d746278746934f14345d047638f862b8c4d38762911f2dcc5a5405580a6094c02a42ad8026005415648858d7e089453e486f842e088c43743a5901217841d244e1910a1382238c47109c1136e238888e8883110426d44c78882131a44bcb35112d2c1e59a8c8e95e72cd464644b5896a2cea23ac475167513365de84cc959b2d5c59b4447888e2492530ca61124d107620e892c8d371a6c49646838d0624b23a4c749124d14de43e853695772cac4964ab195e624922f9c5f3125d250e0d28b068bdf2ac449544d98a12250a22cc223044a13621b3c2170bdd05761b3815c8423116410840ab81562aea502c23d15991af635e8a04935b1cf44d64aef95de24924f1c9e309dd026604d80988d1b00dc083818d008a01b22c5c58b0d190e2e1c5838d09f91d9e133852a8937126c07b46d98db223543b34ba18f86285a5cfc921146e2882395c921020e1caa5cec071107520fe41f8d14881b108c2064b97841e19325b0cb611a252e563668850902f23c440b4aef970a2bba3f0c92b0d561f825c9c44503c92e3e3eb8a6c86b3154c1ac4b8b946e1e3a4dbc423136d1a1636383ab07c9162e2c586270d092e263e186c30f752e1e561854696cf05ec4a6817894ff29fc59b4b3d98da2cf2087cac9021e2b1a3c6c35316cd1a6e34d878d15c525a61c1896906f91efe3df87cf0f750f2e490808f072e014c1e5441d89aa1e443af43cb92560bc42858253083e14ac278433d82aa0bc2108c3cb083a0cf410884668fcb18ac3f24995925e0acc4ca4b6d896e16ea58fcb6d12410e4e1c9868c95ab05144904397963e24820aec15d072d19561a6806687b7086407b4145811e086432a414387b605140a14ab5956a2492422c4ed04162372318c6cd13b1181630286070ec113a62748d0a87272d74342413d8c62322441e8d131a2a32642768393108a082c09e8ad511b9044e42281129707315c5b74b81816212620dfc40307d606fa5bcc0b109310c463e186c30f690c2e185831112712dde5dd84cc80af0c4c02b4b5596aa2cda4ecc85513b221425b3c2b916cd2dd6042831305e52dce2598b4c96df31ac59e46438c8624bc402892715fe24a25b6c219091918360d284450c1918a63e1890f093d06ae2738628835306a40d583e28c8724a4493892310fe1b0c2bf864296d701a404d812696d30d5419387ba96cf022c178486d8d7621b25b2c97903b92d8e0a087a096c30e4468a40b7816e0c3a4b3c1c112ce070a5afc62916f52d76314861896b70a843eec54705f51ca606781de8e4b318c63287290e4a24ea38acca5194e272402b46038fba180a02bc79100ad08d611a871496b3186457e4b5398d62cf464441cd839a073c1784683919a1a0a18ac79106290186145806105e5106e5a58b4d147e106c54c470b9932287a17dc2fb05ee093c38544c3976e130a5a8c62916f62e325a7c25105e12cc604787ee8c1b202c402860c95af1b3456b42e784a208ea161c2c305cd190e42888550c861fcc31e8b2087230e441c983f090db1fcc43e886c96571a7446689a495c3085407e4a8b896e04ec4928979011e07724f1cc8b1932175c5458caa91f314243ed8a6c8fd314041f284a5089914de40285368a93201c35b45378aea1fa21d2c5370a922b821cbc1ad11f106c649381b1074a0e5c1d489e31251291e52383e293c715fc54386c31642108c49189e3134206944924b1f811e195224dc4b70931124624d84908b4b124c2d2891c94db1f0c36187bc94c314043a4c6770cf626fc25d44b9986e12e2337c33d08cd192640288eb05d110be3a3874887571a4c17141b1874a0e5c497880514da248c5a781a714da248c4978805124e29841038925074a0e5c1d6887f0bf217dc324892f14da249c2fb85f9100a24945308923040e0e941cb83ab075a21fc49486c7166225b44fd8a03026e283c3ff8a2702f62cac223811f07e206c40c181b30afe216c432885d163e142451683550fb61f444f9892b051617f424283d500a619bc2174b1f92420d3404782f28c932aac36a88330f761ed449083550a1e1924487885b163e24bc1d28397026e2caa58fc08f163e25b45018137141e1ffc513817b088e24a408f8a7d07e2094c0d982f2969f24bc50187aa94db249c49788050aea21fc5368928969319544904a61925e23445304a6d90d21b0c42d47e18d5a1f82304c92f055618220f9cb9903e62e6a40bc679102d1c3649385750bca19320f2c1e50e191a8647087fe8d231a8434847e98d7629b224ec48307e612743f444f9856613e25a3c9270aea19325a2c1a70c991f8e59c87e296871ba433a47e394661f8a59fc727141110be21785b2965332941868ca6961b218435d885a94931cc452447e38c5227f450e42e18fc6205a09ecca5194e27241708666824b04f409246838d3a1a0a35ac447088a1ad254cc5cd0ba60fca217c55904bb04ac2174237846e09742db4a03826e280a420c033165120fe41f884112752a2e1838c82948f13cc268484d909a180a20cc419083a24e246cc43911b20dea501c439119a0dea318c631140528765868a8b148d237631888dc89032a2c586848093372c345458a1c8e932a643a44473961a))) (q (ReplayFast.packedGroup 6 0x27762228a3c90a727744294bf386d213425f8c55903b52fbe00f8019010a151c17b4bed92561f4c36686ab0e09024604d809105a102a61828085020a02a25f5c923078a04dc47b816115592f9e31e886902f51ab635687e895df13244358b4116aa2bba504cd1d0e9e28225b3c92f0e6e1eaa5acc1af17392c7e03f80730ebd2af6491818d006e250241fc83f1a250f6e490808907b52ab65b38922954f01c4486498792422acc0868a328a671fac5f5428b986e1742142c92b050a261c145407580ea14ca51fca3f0fda248a28cc0930a3203da0eec121019e0772546c925027e1e82532c447124a023c37449fb928203a458446f1925e1d0c37849ad925e23ac55e48ab94ee0c043dc473f8a8e1ee208ec0a5023a0772290c52112451af6491820713f5153e5b88925170a189c5ac44698162193a021c9250086248453280511799010e2a780430a1224bc39b8311125110c62ee89068087010c5398924809f1ae45d040439252153c021880b124a24bc234834b106e1fac1fc804f0e7e22ac2ee86bd08622a3239fc73f0cee1942234c54f0086202c4928363125e1c0441b87eb07f211a2021c9290a9e2494578873f125e010c2ba826f069620dc1f183f9009e14dc5468253135a177433d443184a622121e1cbcb010108361e1845b041a10c2486c13712191cfe05885091242014458f892488d3177400085f70e7e249435e89ad04a60d2c41b846915192a96497852d17d924f639d873717bd24262fb87728a9f153c53989248cc3248423c866109f9153e2a78909125124463e186331065242615985090e760c422a7c9290a12108c2a7835f0f8624244928bdf116e2562484c943124923c61ff84f28f932a9c1bd46ff8e5a2cd2330c66112111b1e0d289248cc3058c141454f8aea17ec2a7465984a61bfc141454f94e62492018c0ad006111a602783e2888717743d5426f856209ba1b7c61311310db643c8aac85c323c417042978ce60a5c517418782c223dc0c3435b950a0f8a1a1c6610f910a3e221835b08d105ae1078be6808705ac49780430dae09cc49487370f8620cc53989248087010c539892482a724bc2f2854e808705ac49780430e6e2a94494404386860dbc1b68363069624940a9816b125e0f5441b89490fd605a40278043051e19cc39b84a70c7e069c28486770ca1034e06a80d2868724941a18a72894f24bc2f288d1178d0206339808107e10d0e0b5892f06861cdc552892886872494539816b125e0d0c4948659125205ac49783430bee1cfc1fc873d0a02249457885f906960f5441b83e3029a129c363893c8cb31af4492816b125e0d0c578834b07aa20dc2fc85f70d8e2444129814d135a1962488c28300a6013c1f180010a0224f232cc3e307f217721a1c57502d624444d58659048e1424494886906852fb64758700868724bc5e388c9100a0d0c3804af183422bc21a1c9290f8629b436187d10dde216c1a185fc81a7034c0de4beb87c61b2c578491182d61cdc4974821922214ec412881a822b19cc08a8a2e8f931f244104be98a121f5c3198a2c8d7b1af45e485dc97cf2a3c2894601925e1cc430048219192208252cca59125d080e49c8a2f0406070a4a8c4b712a103460688a3a97cb001c05c4b6b96d60fc2522c7d70a121fc20b5ca4514e624920b4c16b02d1264e4c98928922308b4488813907012f8e32d851297c312dc3294bd987120f9a5ebc7c30d861eea539c92100a208645e6408180ee0202522c35f17ae118c5228a7297af0d7c5ec8a450e76108c5ef892494e72f5c5394bdf834a11142aa4bdd841e03625edc65b15ce19325ecc509062224a25ebc1a512492e4e5c9892497ab06942118af1158b11145624bd38f8618cc5b44bd1826a18fc0908380851f05640c5828e948b29144908051124a08645e64083924204140414bcb83d22f2a5e7c15903160a225e6c92106a60e5a522ca450a121cdc188892882d305a41f14bcb826a18fa522c94312491fce35d88610fe6291258dc50916352f2640686b6978f1ff44ef87aa978b24840828a689787248405789210432023c1a6850a935719344d5865297472e8c2664bc1901621425b9ca1b16e52efe029859295eb2a8457a49c78036006400e89c694bb31bc44b41b18362190a4fcc75d1871264634e8b208f3f297437344a1894224aa173c7af093109be13782e68cdf1e7c29845d1925631343ae842e8a3b14742e8857a8a43081c4fc44bf93221482218c4310cdd110622084be977b1b0c42a4bbb8d2619925dcc509171d2ede04280fe8c2b13f430a4bb5924604cc1bf811f02f11a6e34d841d07e514ae47589eb0f6a203c406890e894314ac2504bb3805600b407d4767924219dc49586b9124214243ed898509561d9a5d8c43911a225f25d4c2b317512eb625582669757094c3558a9a97530d3403346258a1218925b1ca7118b529263e18a48907706bc41d44a1894213c24c1c6a3148d1fe6499898284bb059412e45618ff215841f242e585ca0fca564c427054a17aa033c44500cd2b1e4928445035a2d8a272c0fb1249131e26384e4846f08dc1f945cb840a1e3a293cac90a4e2b1a2e4c5c90b9624ea5d2c46b09cd2dce62d8b5798de2bca1ecc42700fa070a0a1c14307b129265248aaf0d7e1aa41b34729924a2d5c339872907e12d5e0d98b3b849e) (q (ReplayFast.packedGroup 6 0x1b41638127012611fc39b85e502ee24845608911125107d6089840107ea100c496828106a611245f781f48503249c2f289210afe17ea0fac0070235061e046808717c9046e05c835a811704fc0c3406d811601b4555892c80db022c3e3840107d62aac16b8305000e022c3e3806d1256249c2f2811308020fac167807301720f8c54289210afe17ea045c06d125610041f583f50806022c39b87430e9624b408d892106a62fbc00387b9089202e41e0411b81161d2c49385e50e9a1e12045c46301161ed43618928811701b4495811307d6249c4cb85091242046c542808b07c608cc4938509124201b4495811b150a044c04583e3000e0ffc487850d0a1e17940fa828108020fd423186990daa21bc3dd8b6904a61dc455f4281822610041f5892d0e121ee2119c3c515a5022e4938509124202c42008403011601ba08dc92708c61424490806d12560fac20189970dae0e6c3dd8929023608cc493806d125609dc284892102260212119c2330a1a143c2f283ff121e2b4c1b3877103e908ce05c82ad0a5624b20fac8cf1092230a08dc06d125609dc49385091242044c042806d1256249c36b8b690a122484058840107ea0bc41408197000e24945ac80b8810b0214045823280db249c231899702361b5c1cd806d125a24a42ea892d16562c820e2c9b31241065e4908105176d01b6494811b076a0e6c36b8463124e1794089840107d60fd4201845708ba265c1748027005a00ac036811b005600b401383f9076a1b5c23189270bca10041f583f50806115c22e89970e6e1d2c3a688ab0f7228a44998303124214f45c384fd041e2f84078406d80da17545e489270a1a1794314893316561d9a036c7b9124e22c449083f90bca0c0418182ff0b96071403689ed09fa064c099817e80db03c425b859f00da24145da406d8a8e065c03681f5120a25a2174c40107d6118c17487370e961ee451487091241181e03989c4838b2484493815509fa14f428681c482ab249c2f2878f01e2083c25b815485d310041f583f50806249c23188b105d2248438484490f720f8c3e1800716d22fba08dc46307d6265c49486b90c0e046c4968bc9124e1ae449685d50a1a17943148933165a1d9e1e2837b0272145208dc4630d72249c30388b11242044c20083eb07ea100c4cb8767044a088c4518bc902ce1ae44588921015a21043dc8b2d0235228e17484490e120f8c3dc800717a62fba3b3c4630d72249c30388b1124210041f583c10f722aac59a8b6900ce2492174c40107d6118c37f87d3068a0b3c04a82e88e13100c22483050465172e0568035127228dc2e5411b92d20f141bd811b0a8d0f060898403089224c449385e507d60fd422b845d132e0c14181800705da0f8c1fc80351082151c29e850d04e2071410783c1171514f649385e5126614f2303c463124e1794089840107d60fd4201845708ba265c39b874b0e9a24b43dc8a2912660c141818921000e1124176893107c60fe401a88410a8e14f629e813b0b3e194c107878f01d20f0451b453d8ab2033c29e896889171f0c59a8b6917f5112604582ac85d301cc119c00707c5055656d86530a1a24ca089c99708c6100c1fa83eb0802044c17488a30c0e24b44b384490dae05544948001124e179451489210466223449385590aa61534492890f0ece023c245813b131616341aa8a48846705dc11983550fa60bc2119c88d000218dc49982330a5a2952224c99708c6100c1fa83eb0802044c17488a30c0e249c2f280010476094c224874d0f0a223449089f70ab2154c09d8a4c8467143c24782330f6e1b7c3844a558bca000429e8bfd0ff128a63ed8a290f0929262af87f08f9f1f3c3db4449924e1124167807d125911263e3849f0a1e11224b3c017002200545234607802e004400a8a4712550f7e2f283e50a5a0f7c3038bf888931794000890f0a1a203c22448a382260904496453d8bca0f94424853d0ff11e163c2892685d3044c496807d05d10e762a9863285d3044c496800108020fac1fa8403124e118c4cb896705d2090449642e9859e024416887c7114624a417488b30e9a22b445b839d0f8e24a4180892705d21d3435c800104a6081c51d83f1006e29543db87db124224cc44684991006209a451c01700220054523892a9007156409d4785926617ea3b4c8350aee1762174c7c7093e0c8428482e912410e763a18927126617ec490839d06aa0bc40478924873b1ae43db80b105d3081c51d8b86840319b433c857a838b249c2f282710336083c0744113900610040a6811307ea249c23189290f861cdc0e285091242080435c8b6905e2023c49242019242016c49541c5953e24a20a7c2010389044e4948463124e200c0a7814d048e0fac2018997048208fc39b8bd70e6e29241e28a4512421bfc49587c306aa044c47587c30e6e0ba42958ad1101e1e945ff4113921a2bdc5e8807f00ee285438983f111461da43c2804702260e741414bff899e1dca224c44917f22ff609c86a497f72484492808f04322a342854bf98aa61fe2401c803125129961038673010204c431f480387d62fdc46684630e6e00042008403124e1f0c557869d17f22fcc4958b150d7218a424f892116d2200c05882070d3e230c5158a65124a19cc224896697f31cdc5244bf7826e1a925fac6b9145924f639b893d125d) (ReplayFast.packedGroup 6 0x118c03285f90bee05240f689270bca01f410b8085125624942fb85f900da10041f583f50806118c07080ad04ee012c49487c30c6624445e98693110a1eec07d865903860e9c066803083db248448889288293249c03285f700da118c2ee890f142624a2070c92508020fd42018b9d07c6001c04e81eb03c5021649385f70bf201b423186c91162248404282170d4e221449440858bba243c1fc825501090196032821701c21a9c442892881c324a40168923124e15a423185fb042e088c112806d08020fd444282530f8618cc3dd892112561dd402d4065805a248c0a48651124e07b40168923029219444938271041e19dc08984010806019417680e100e60c3a070c113005a248c49382ed07c615a41fc802d1246052432884b700da10041f583f50806249c2318bdb01c201f41f28a3b1252175431487f10dae24ac1aa804b0a3211e429184fd0eb214a447588c283db19dc49041c3947624ac39582d70fb9019601689230292194425b83eb07ea100c4938007013a15a4326865b00ca076a0a4c02d12460fd4201892701621424286890f124215bc116855901c2196c32984b7124a023c0ed40e1845a15641ff8921022601b4016892307d60fd4201892708ae1174231899701560f8c070820f036a267c32940e180fa248451d892901c209140a440e180fa070c51d892103da01f44908925085a0384085810904061ddc1c38383119a1a74438882111850386070802501f60d545c441ed89fa03840198673124905261648a428227052401689230226249c23181ed0002249c287850d121e00042ee8bf883db19442fc8909125105261208017002200544cb814908c601b408981ed124e100c1fa84b70002142448786450c8e24841168559124a023c0ed41ed893e1f0c4944149948e24aa089c463124e00b44918569022609644908241000201b420083eb07ea100c0a386530c9a143c28688030ff1051e03e82cf0f8e2abc4944113805a248c120840107d6100c493820f0cb601f451d82cf05a2249c01689230ad2118c3e380011252044c2fd892100da10045f983010a8e24ac27e86b9064203845b4802f09c901b6016892308020fac1fa8403124e1cdc459874b0e9a22dc4968785124201b432d807d0a2604e40a3865b125a01f428981390892190409d8559013a1fe41fc83e304822fcc49583fd1251051e328858d17f2258a036c06d116e1d2c3a687851242249c01689230ade1cdc49688b307d60fd420186530c9a04ec4b185590aa208b409c8a7880db100c3a18737125a249c0168923116e1d2c3a6856f0f0a248422488b308020fac1fa845d132e083c329864d117212dc09d8963124a15641ff808f045a187c0f08139014e05240f581ed028e0fc427e850b00da0d2401f877702970f8c120837a828f1cdc49682451155012649082ed009101b632988b9096e03c2024c3e3009203c2016c40307d601b409b802d029624b2089c8b7155d00b603683eb0806243403681f515ee265c1e28b210332044c1f5840317a201dc1f880711262044c00c8007051201b44cb81f5078a2c84165846315ee0664123813702260fac201845d05021cdc49386d704ee00b4015892b1252092445887c30baa092c5b489af0c7e088410388a508f22ecc0a3821e850300cc09b83c5124e081c290817f007a15a4140428980e20f8a140c7370062211c4908a15114e17ea0fac1f5125109fe5e787b9033e060414441f9852228ba031c063050907d603683eb080607d4201806d040e27420fac68700fe24320aac301049e27ca0a5c20714f101b60fa892b08c60554496873700da127c3e1892880db249c284892102aa24b4468850f0e6e1434492852d00da091c0fa892b06b60ffc11280b10bca044c20083eb132e2cac2bc85ff17f204e41e28381062604e41408921124a023c49385e508020fd4201845708ba059c01a8aad02ea052c08f81f7041e194c25b81e10a1607e413f431387c620ec03f8665125109fe1a4893882ab0a040fa892b00da091c49385e5022610041f583f50806115c22e8997111a0c4c4908177089224c41e2824512521ae41b3850f016214341ad852d044a0ffc2bc85ff17f20d641f18139070200d4556814b023e07dc0738b3709fa09fc1aa815500a61c121b3c1f5125601b449486b9048a0f1408984030502112449889270bca09c40cd8085041e003c01a8377020a27ea1adc50f0a1a0bfa189c9270bca15fc2fd4085810a10041f583f50806118c224870907c60bdc003835500f21edc05d87c705a50bfe29683e50abe134a174c15910690a06494828108c607d4495892704aa1f4c3a1806d0bca1ae431b82e9044a15e41ef865285d3091c16b428188c607d4495892704aa1f4c03682471252176435c87c50f8218dc16b880f13721794336867912561ae41408aa30b050a0649586b90fa61d0c46188e30b461dec2f641f5924e17941748281125a118c0fa8743124e044c20083eb0806265c1a984491262046c00780070e12041403c80a905a624a43e38a45124a2c8c0e586c314d202c43da42e9924215fc2fd42d78e86296a140c1f5124e1d0c32441f583ea0a043e18928850307d439b88d107ea01b4123828108020b5c0bb8127124a044c3118ad1062601fc003883b02350b5e49385e5124215fc2fd428183ea249c231840107ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2e42fb85f9005a248c2b483eb07ea118c3598169124e01ac49285f9116a01944958463125224241a9892d00ba1caa0b4c0a304fe1dcc494415584a628f20a4cbd314f62212040c9250146007c04040df90fe20142c7406b924e00b4491856907d6100c03581210ca6083c06f8019003e0084040892481bf249c01689230ad201ac329820f02422de405585fb00ca24ac20083eb07ea100c4cb800701be02140a4801b078624920a4c92b06a60fc427e804702ee03fa06fc20f124a0d4c047872b05fa093c1e140a3924a19cc1f8863f0146078a042c92b01720d4c127818f033e26c4523406b924e00b449185690156019449583530bf610041fa8403132e12dc492808f072e0784023804b03d607a41f88007049e291c0c782fc80cb249c01689230ad201b420083eb0806118c035849f03361f1c042892d02920214496802d124601ac0cd806d08c6127c493856908020fac1fa8403116a17e42fb802500fa037c492892902722a242bb808f07fa070403282ad02460f920a4c6510bf609c425b820f00fa24941ec875b05a60b3c0c789290ce61fc40178355072d048e0f481550ce50216035846300da127c3e1892880d7249c035806d005a248c2b4808501de243c5e4892881df17dc28a408580d602144938463005a248c036840107d60fd42018509016224a43e186b90dfe2f245b4890f02ee14e40778bcb124903be28581c5096e014c2b3406b924e118c287850d0a5a1424058806d005a248c20083eb07ea115c22e8997125a0094494892500d61ae409c87c706820c642b18067058a05dc181898b04a6048c1bd83bf02921dda035c06b000e100c1f5802d1246249c287850d0a5a24b403e8025124a1004167824704820d6c07785391795052651b8ae0824714ec2b0406b925a249c058802d124615a420083eb07ea100c08280790f020b4c107809b00d6078404b847b030e12dc45a86528243249c2f2859e82332bbc261409188a621a42da408580da00b4491840107ea100c4938463010a24b4021892b1252024408c8b150dfe02c41aa8bfa810b24a4042840308910216042812f0806265c0918924810b01f420083eb07ea100c0908149125602e4492818b010a118c493871d029224ac5398924810b28f40608251060a05a417680848317249410c867e8293118c03689270d7222c420083eb07ea100c49282190f422a34047818516920d545b487f1151202c430a412188c600b4491806d124e10041fa84030086024408c892b016214243d2848a8233010c54b892a81eb32b430840df8d9222c2012c0250066248404fc02d12460fac20189270ad2096403e8be2806701f4019409180861f0c04f403392520094036802d124610041f58403124e118c2b48187124a20ec0f5803310e20244494892310e2249c2b485e50cb6112c2cf819b119e03d426588b90b4e19e428685ab152a1afc34a881b06e216b40db87c10dd60bbc3dd40918a2607a412c85a70b42124c0fa85dd0c9a194c28685ab152900ce0c38929004a01b4016892308020fac1fa840308c600cc493809b0aee037c1128223042e1afc5b48bef05ae0eac123809081bf06d428786c50f6900ce019883b124900ce231840307d61004016892300da00944948033124e000412081b50a1e284c36281c28067061c4cb800707c600cc1fc8121036a0df41c0822504461afc123839b072a1f6417f81ec8067001c0c38927005a248c2b48929004a01b420083eb07ea100c231899705da0f8c1fc81b5006622bc49280df0d7e072c0e98119151209145b4837b0dd20e6c1ca83ab0315037e09d859f0a26194a019c00707c60bb4036840107d60fd44cb86bf00661afc00e8a89048a2da41be80990722244c28f403387e213f401980df12d605220fac007125201b4016892308020fac23180010d7e1a54400815507c6094c1f88a8916d21eec4c986f5052a24ac025828482ab0074003806d00021afc17683e302aa00cc18c89fe83db094c36841c38cc60b3a0dac9270ad217742a2890f17b6144c326418b8bb209fa08cc3f109fa00fc01981190205061e0168923004a0fac1fa84030382025c047892482930c640aa41198632037a089c1e901dd03d62f2827c81df20ec16982cf07c6063c1f8803313fd033610c8082812f249c2f2859f096e0782042c44907c621042a383f105d21ee2032c947041e025a012c0cd010a0194089802500fa02a40f58924804b001c176840307ea0fac03e8119004a112420084630292055418080ef05a203d4494815903161da41424149804a100c03e840107d60fd40c3817701de05220c3c0fd011e24920aac4fd000e0fc41f1803f01f6249208cc0a30232078a077c30105a2056417e402580fa01b420083eb06aa0d4c4958345059e0b4c0c78709015a01b41aa835312560d144ad807d07ea100c01280ef01ba037c0da803303c6028c2a34025815a01f40a480f1004a037a0a4c1070ce90336036892708c6142449487f10fb60172042c06d124e118c49080850a2222c4367802d1246249c49085090bba19dc3284085924224a402ec46307ea100449589270a1201b43f88a4502aa0d540168923124a0fac201845708ba15a40cd856b04b217ec2ee820f00fa25641ec86bf0f8e15dc0f386730c5a039c02e87d9079a094c4c581870d150196089806d124e) (q (ReplayFast.packedGroup 6 0x1b340cf41298252135a11bc2c1046d12fe049808f04cf248433b8509097d07ce5a68b4b17322e6c0f9863b0965097e13384c504be0fca291c92502822ac228fcd0b11a6282228cc7371175145649381a70afe17ea289c12f002e06a421188f2891b19dc25b848d1249144649787f516250c6618c89208a0b10e421a8423125a1cdc10f440183fe18cc20044f7900e0d12269c6c309a5139608f8b0889a715d40b444bd900e1b4c42c44bb900a21fc42b438b871628da17ac30105e912d63e984a18e5a2e22249c52d1359122e44386e5161911f6229892e88f30114078427b84f6292a233c3e30fd62c8a225c189026605fa224c2410d49110e49487c30f3d10c6366860e885b02bc4a94031806224a203dc92d054201ea0edcb6503b509560d38254881b23ac17789c110290a161838caa806300c44934255880e2052018c6cf0e86143c50c82850b1200c4490892d0f8e01f412a80af092a123a018c6ab042e07fc10987e90dbe00c2201c1a70bca0eea200c5731239030e05e80c3059d0ff63638b9287d7091c4c84379831e06cc1bc43df8fb62fd21ecc92711620f06560855e85f70d2c17d43bf888a241c2af892e8777081c4e843b5924604cc0c48aac8763094c406830480cb132403243ab9336287449143a7881a24ba115c22f04560434293892084fb108c29f892e8447089411183050d6e2444129827d12550e861f284a312890e6e310892a872b001c3404391896a2d2c23a8477164e2c944ba8b4c871f084c5fc438797aa24ba0a1c87f02850e0e39989a686ef13dc3424119946204621bac22909410dce562892e86e31cb45c741b583fe06d203dc07b12590336066892080671fdc019404f8e5a013a1b3cbdf125d0d664458816868b1cbc1d543438e6219221a0cb0f12590cce497860b0815061e0c38926855f23044974123855e048a077c57901dd02a603c80a886570adc5f9432590e60d0a18ec36315e109d613a8866863326ac49343138e7a2f22187c1a3173909de13b8a84860b085c44242ef94ce24ba174c01d003228fa16bc023003e28fa165cb3112410b2608088f8858b083c4e642ad90fa1fca14ac55f08610a46496830114ea056417c4289888e111453142838a8e257a140c0e7061607063b1892c82f70e040e0817a84f3160c3fe40998cae249a048c28112521b5c493857f04e624ac443827b06620cac13c83b111fe0244287850d08a6216c3d487af09ba243c1ff883711d9024649380990dae0a04139892b04f60cc41958279076223fc1118929042e02444918811165a0e8418e813705590266140827b06620cac13c83b111fe201414082731256249c494827b06620cac13c83b111fe15fc44386d710b60264493857f1256221c2fd89850bf217dc37086ac81332484047828112521b5c493857f04e624ac443885b10ca163c551829104f60cc41958279076223fc59683a107760c941998283124e02642fc85f7128a00e429040999246249c24c8b970cf219b414488e1052a02644a18700855b1d2c10b8223044a2f2435382ff125a1164316895706f50a56470852f0ed627ac4964289851224aa148c28104f609e436542898b4612bc2984281850224a2141c0530952177424d4281924e0cc41958281050611f2142c72d17410a0e2bf8b168503202c57f4041851a0104141427f9242023c540427d93ba248212cc439059d092e493857517b501963f1806484931b2c4924221888624ba10fcbc7125d080e21a824117ed07d668c8d4f167d002633c800883db0d7c25e41e3826e10d45478ab683a7248425185050ded070e0b089228383289c4f041bf925609cc0df409586ea04cc1b987b9012a28d204cc92d026e01f421a85a9144e02642e241bf87aa2a0a04cc099037906de22d8466836b24ac43e87e083571cb45dc419f8a121f6c05d418b90fa25845ca4187897626fc24c41779246081c09b852112e205ca0b4c85310a901ee03d830505a505560d385e50d6224920a4c35506961fc20a3c8cd16cd048e039883a822715d44d440e1802e0044279844505e103561aa834d0f6d027e43086f880db2d543f68a7e80d7160449340659672248c59287ed03550176404887f0c3500ce34a82e280632234388402d84a61aac17a40259242042c1a480fc800f118c012892d005a248c0038927124214242b485fb0bee17e43b98928804b249c00389210a1200b44918025124e001c33b8920804b194445a80250272027a003c3eb0806249c03585e5124a00c40078017000e03840194031924e01ac2fc806d08020fac231803101620bb40008929121224b4120814680671bf4421403182460174032892b074e100c493806b0bca10044928b9d017217dc2fc88b500da0fac1fa850f121e00041f1804b006224a43198033110a0eac0aa4033925a01f4019813908f606fc0f580d502250176494840307ea0fac493802d124615a403585e5124a1acc2fc88b500ca24ac036840108c624241a98959125a0e3c544805d0e56028a091c0651256100c493806b080224945ce80b90bee17e445a806d07d605a42878509121e00041f1804b024624ac00083e3009602e413f81491251048e4948403124e01ac2f28401124a2e742fb85f9116a019403683eb029224b403e803308f607ac091416980ca24ac201892700d617942008925173a) (ReplayFast.packedGroup 6 0x136284812f00de0134097850d0a1e009c492852d128624a41bb84a10eea0172037c92d054a249422281a50729013609780b1004e2494287850d0a5a0d4c395808f088a01340d385e5114e22dc2ee808106a62494395844507de025c051802300de24a2040c2f10dd2094c33981df0ab221fc413404d86a62494395852d088a01342028a77054a0fbc20482b9118624b446688d11796021450781bb010101360038925009a24b439b88c308720d7c2f5412f900a2bfc494409786a6249422281eb122a065c31f804b013a13ca042c353124a023c22283f10e52093c030837d05e604e409780ef010a24a418983e481032494010808312a20202026c925011e11141a986e90e56191c0918bef012e101c1b583ed023601340514097800e2b22037c08f0cfe24b43e186930762188c1798b75053d0186127818f05e5013649189210242025c25b813b014e142a013c0270a1a143c29d85091242249401380b1121e23ac02681a5011e22b444f89df088e24a435f8061080a0a941f7892d0f860c4c34983050f76188c495825306aa2dd439582f30e52015c4de825a80c3001c0268027121e24940d288ad13be23ac22382230d0224b2026c50f0a1a249401389430a7500ae1598bc2804f0ffc112821d0a1224844758925115e277c0588587004e248c02681430162249447585091242009c49189df115e111c456858707fe023c47388e1000e0d7c0308007124a248402683ff11da02e4494892b00de1b5c49288eb124201341ff808f115a239c47084470f7e2a5c192835502b60d54490808f059600ac34a8553111a16b45b6415b89e60cf41f1406f959224b2030c15b00de0fbc20482b309e617fc5e58553045a11ec0f5806101c2154c44685af0d9a10c43df885e80c324ac1a9804b007e03fc127806080df2494223806e82b70d7c0038925159224b20a1c18b1256191c1f1838f0976012c2ca848d0ca504fe0cc837a807f24841f884fd007e03ea070ca7305961bd4495406f834a26d2026c08f035e0ae403740278a121bf4013892111d6249400382a5088e1a0419c892b10fa277c45685870d9a216c457843715d6239c47089290d5a219437b8355069a1eec3e080990bf9009e49680b1088e23ac45685090b0e0ffc112821d124a248404788af13be0d7c1e28027016214244928921011e06bc15c806e804f009c4928a731256013415984f30dea0b2a026c92512420864047804d031204fc0ee813303d2056a026ca731256248410c808f1786142c1aa8a971251009e1c7855310fe0384457821d13be08941c781390aa62494490800707fe023c456844707de0adc20484f31262046c237892b06f60e0421881990b36009c5568841077a279c0fb811f009a0fc427e84b7027629a41ab814281c3082449586cd01c2216c25b8653090e0f3c16d83470bfa250c3df40e182720f141af89251242023c366885b1032166c07081670d7903861f180e106aa0d3454b892881c30384285814d03ba0dfa37ec9df15fe24a237bc921011e262c12980991256168c2578828841309dc10446f586aa28e2013c8ed07c624a4013802b152e05d44a886948ddf001c25346eb8e6e0aea34ec69d12511b9628483de8dc324b4152873e8dbf18f43774135826a19cc46f4285990a24b43a982848c0f252430346d5800e1daa20ac92f0566118c20a46d3800e1a8c21385ea8da32834367ca77125d192600b800f002624bc35185a088672dbc59e829d0e8d0ce613b865884130d4c32441b78866082419c81b6816f005400980b68d93081c35846c7925e054c4ef8a628d6714b449746ad90ea217442d46a792420d3407e41ef83de249233ec64d186e286a170c8890cfa0b821b3c42306cd0a4e14981f88d4b041c071c03701c51a660a68a9a8d071a0c494468b925a1c4c3b0824714050a1e2fc88ee837f04145544163925606fc139834f00a2058c14342a985521cdc345895e8c83249c2ee87848ae31904493455596721fb431b43f5888e0fd440a44118822265c2aa42ff8ae20bfa34ac3550fb62d22032c0650c311a2e180892c8cff111433f4685924a021c03481e08cff0a943ee43f79016111c1fb82ae8cc715fc43f885a8cb3191c47e46578afe2a1a240cab31242043424045ef92561aac44685ee8c9b2244449829d18b519261f184f3169d191e1a9808f04a20382273c4c909cd19161598a9a8c8315fc2fd44c3956a130a31dc2530d4e1e34495463796822d52318c101152d0bd60ac82f48c5b202c43f885a8a771b54315853a89f3118c27c462194be249a30fc7f51359186e048891e8c2b233c3fa840a8c1f1cec15988328c1701fc4aa45cb900a2bfa2dec92f08c626522d5c6b90c49169e3af8928842b08545cf45a1925e118c47e84f88b03221c36688548aef221c31842f797222e9a04fc6c3013d026e4958c4d0eba2e0a034c06901360bda141c2a105050b3e21c8b1d059d15ce43e86cd10b1102e223844510390cce199840b125a1cec54b41178d8a20ba06bc11701ad159e36689168ac724bc2fb89ac8aa324bc2fc86f08a8b1edc4ea87b48a7f202c4d640a5814a05fa29ec34b16b514ee2bf887f10a1116640686a708b114e621c8423043d134e43484d28223044403c80d68a570904137440d8a5a1032294c6b90b79149e11f8aca89af24bc40282ee8583))) (q (ReplayFast.packedGroup 6 0x3942668b01030e12642db892d19062dc415f84a9091202ec08084290c4e2e1464a87030f6a0c4464e8473189a30e44548b6f054e10bc01640f9944e0e7c31e88550afe249a02fc92703720164366816d144e017c01e802f0576248c51385850032007402c88f7110e1b3402f819d007a00bc49081df095216dc25b808f01f10aee05885851242126425b808f01f1077e2fc85dd09f200040b282ec83730164366816d144e00bc05889230b0a006400e88f7110e05f40ce803d124224bc04784cd072e111424384df105a156415d81df064206e43ad4399975e2ce42c58b8482db248c0b6863d0a3a221c42a857f124d05f6405817d144e0e6431e86f882fb202c2c283b310a101660be805902e500be017855702fa05cc02cc923078a221c2c280588aaf00f402f80fa80b318f42ab8928805f00bc02c80fa8c0f248c1f189310d79029609880a4805324a42ed8029125a24940d283688053176c1af8927005214243048925082e0c42014c5db0052250c49240298bb600a40d28924872724945c28627072500a649289210f86176c1af892702ce248c01484170c0e009c4ac846b099a1942304c9431249181e1dc83388c07118c30445f588460f0a204ca0b081117c65c6862715b117ae490834d072d176e49481671246037c497402d949e33cc01687530c2232c467b88448baf0d541a68a968ba3202c4d645c981f624922d9c9270a121d222d6c07d1339078625b81e0876b248c1e283b48b3721f45f6459586aa1f6c3e9865f0dd115de210897c8537014c14d456582c2229217cc2f3131e0be21cac2a506be0e542fa44c9899224b22aac5db1275153e621870e850b0f14590402d805a0a12153cc89191610bc64287c318710a8e15382a287430e845ae898d111d152e0c98bd88a4724ac4468af88a3b248c1e28a26880b1a2449440e581ca1d5214eca5d053a101228cc3830aaa2c9a208cb39082110a65ab8409053b0a7462b408d92420d3c3954075811a0a9c03a41f183e20e3421445138c661a441f2449d8cee15a424e450b92460f1438344f988a6245a27bc92f034a0ce2273c33b0ce111e6490810708f1137e0d384b709310e0e1c18b55159a25dc27344cd896e19dc1cb44c9867623d2263cb55140e0df2260c7d10f821ef225dc5830bfa2072250c4351521124e49682a1127d120640f88250b750a6e02885b2852f1e0c2e4851c83f307e414d867283f307e414b447b89ce2d7223ac46300dd11c63e987450f6511be0f7856488d70d541a687f0885724e4517842a88cf24945c28627171a2e8a21bc57f0931109636689e8882f1cdc497842312790df61be8b55159a25dc5d2441184722d045668555164e2e9214fc3ab077a21ec511829e881b08e4260440998e22bca203cc71160d10166388896880329c432643ef94e231721f6ca1b0c990e461c88b7c879f0e445bf400b8722002a1dec47516fd0eae23a800a87430eac30c438f87562dea1c1c4c90be10dfe264886a86fb11ac2f84015802a181a1bcc40d125d0dde249892e86eb14041d04225844a0e3a1b5c6b9070506260c4892685531d0c15443698daa2c0a1adc4f9125d0d1e354863a867b187c497406f854201ba0a3c147125d0b3e46682ce86732b94497421384261002192c519125d0c06113837482b7056c49342f7959e24ba05bc2b5016d0b6e208892e84ab202c12a42d1801e144a0fbc6c109ed06d610981b483871f5c41187bc80db2ebc264886b08ea070c03681f6858724b42b5810117760f92019c6bf0e8200ca145c6b9142d07de0fb828a828b0d340a2428b88e20a2c5bb42af8d76245a14fcb7708e10a2e5bf8a2284b715fc2bb4257924a2e143138880847311ac435422d8562247a111c925170a189c17b41f780162dfc43d41c392422acc08684c0837710e421182ae835f010c0e141a98fea102a0c4c5790cf5057e145892882b7196c386414b8a96154c2dd82390585050e122837905a104be0cc838081a313f406580d081c721fc2a540e1924201441ed40ab802a00340d48aa6814704c41f884fd01c5009e01385091241025e4918421076a057c529814a80bb01744964081876a13f202ec3011061013649182030d7a0f8a01fc13f02f500b63a985d6804f009c0588925170a1114026892b00ba001c0168b390722002c040892d19061424286850f09921cdc55084810a5a21ac4c389eb16822b345b88b7f144623a40d286270156186443d84cd0c961384538864d0c2600fc02e8943124900fe04b83ef056e2ebc2a78c430e462bcc01f850f0bee177412b835a807f230c4668cf3179600fc286850f0a5a1cdc35b8928807f243c1ff838f07c611ec0f58cb7125624a461b86ff152e174453e8c9506aa1d4464e883d13c600fc45484ed09be184400e8b29041633dc5b084eb11a634344e9877d1a321c9c21284c70c061c846818756812f001c211835f082d02164988466810301741528925088a06941ca406f8676186a016c05d124a023c01380b10a121434287852d00de148c0408085004e0174287850d0a5a01bc0408925088a148c0478a8d04321424026892b054a048c02489af0a8e00b4446895c810b24b439b80ab07c61fbc1a680e081032494222850f000e00540008011056e0da42ee84170872230c39b86d3125901be0d2892480bb013449588050acd) (q (ReplayFast.packedGroup 6 0xaf404b891b0662070c49489010dba15cc25e862b15ce0634281409596360f6c087862b0176216c36e8928809300ac062805312561b343e980490e8600c41bc814512490126034802b12561aac36687d310fa20a40628053124624b405f892f124a0124490892f125a108419d82ab042202bc04b892906620c9c22f871b120203ec34682f9048225a41c5809503a20dea024c049021f24ac35586cd0fa621f441480c5021e24ac36683db10fa246c3e98589089e208c31584bd09ba24a2087c18b02d2043c36e892882b716c413c406980d2179401586f1004e056a1bcc3db0f66009c1bc406980d2196c310406980d229cc4924069925224ac1be8925125a2c0c0d3806888e3281c31b40698cb601a2233c39f08810df62698928844f32641138b52833f0df4503819e8867340c46d442599ee1092214c7571a35082e10588d2884b082c686440d993e32c2204cc9d1139101e64e8cb08017002c43d44059a9e218a1fecd4f10990f1e6a8884a87573544431439f9aa221321c7c4bb125d04d600d8134852f1dfc14b4387873e24b2199c35f0ba10a4e2d6892c83f30a4c0fc40158026005218ec4251255089610e8224810f021c49340f981f224ba15ec603125d076e0ed892483470f242a54075834601d20dbc3c7036d084e287821285130e0c1c742578cba219446b41df848223f20cfc40d16a906361fd815d057a0f8a08cc6131135026e4948c370135038606580fc818b166c49540bf8cae24a205cc3d50a8a1eec058835501c202e405f40838a1202c404140bf86aa1f4c33040bb8a121f5c2c3884f0b12208c3d94097925e0aac2bb406f8fbe046a026c2a1012227ba022c00b04ad00ae043804500562494539892b0a6e24a2015c02b124a29cc022892b165a24a2015c06f124605841da8929005601bc492804d124100ae496892514e624ac35c80450bca1b1c39b87c30512009c01587b4809b248c0b086bd063a01f4101804d05460bb43574049924624840ae81230091020661b8929125631343ae8b7280d3132c04b404580d201144928929010201bc4978445032224b4021892b06be196c35c85090f861f6c08c894b168d01a64928045125e24a4037835f00d20204494892514e624ac32d84cb012d01a6539892b1242023c10c892f088a01bc0d3894b06b60ccc56384f313e21a52022c92512520204497806f017e0114231892b0a121ae40cf892d0bce0da2022c045125a24a405f892b00de249449780810cb60da40d384cb012d01164928921011e0864497806f08c624a405f892b0d72111406281a70bc22a3405d8ac706aa1a544f8804509e6165403440c5925202fc49580810996196c04b40bf924a020432d862114e5026e620809a812f1ae45a3850d012d012649082190091020604381de809324b41528921124605841e283b508420174040804904821b844e3818d08f2031405f41df80de249427b8925124624bc490806f076e292c1af8386832324bc1528616827b23f41b440978aea21a40ef406980d20fc2037c92500de29cc043c57f0b6501a604380690b8501be037892910d224ac2ba858080df24ac49486bb081224ac494886d027a248c202892f124a057422289210432023c0918191042200ac1a68ba900de04cc510830308be0ff404b4191827a0c1c64a892b12521d746268baf186e2c9c23b83ab15420e0c1de887b09b62254490810d15660e3c3bc8b7715da297444c8405125e2494047821915ea1aec0a1886d19e60a944918191088a35446928cb70852293c6208c5716de101c64e883d09da082c46e8cf70c2213bc05d83550d2a2fbc0228d0316c2147a1fec3c9146d02ee05d850f0c610b262bf85c0827b24ac494887d027a24b435d814307fa14243ed88f905921ce41fc8589094a19ba1fec405125e24942228921028a00ac10c804500460ff209ecc83189a24ac494875d175e30dc5938477075624b41608ab306fa0ef443d84db112a184c4908cb7124606442028d511a4a2a8457a810d071e1de45bb8aed16ae21b467984291882315c5b78d03027910a61be8baf033904f664a8c9d113a293c641813d125910260a1857f122e201c5304401989a24ac5b18400880b201457f892883df2e6c0f78b98859b008c01080e4844f089c1148404845f08bc11884048187006400d80e4817f0b3406180bf128110065ab89f902d90fbe4968c85060e2bea093c2a50a8e049a0a4c35314a205221edc50d08e10e7e26787330ebd0e660808512828b05144904367886632221b2cb41098d0c862f2892e833b2e140ce892485f305741ed83e2857f0d543ed89188117022c1f842bb96be119a0f6c27308c607b2153c87d0fc90a765b7840683bf21f4315885a83732d8c204416d988205b20cecb5f0be105f61b2852a82db0fbc214414390fa246a08cc6d10f79043e37986fb0f6d03e60d285f280bf050c496405982b2063c17c402f86ce24ba016c02d006e248a016c6cd00be00b40178887073e18f442a857f124d00be51383b915b900b602f86cd110e03e4017805f175e0064491801d00b223dc44386cd02fa067401e8921164e16141dc8d2510a2276405880af154200b426f8396805b11dc559837d077a0ba459c8ba516be1de45bb83ab10f61384490810f023210041cc8c4307de0a7465b8cf3124e3544443801b0032) (ReplayFast.packedGroup 6 0x16649687c30e5a16f43dd876d03821a4c487818680ab24a4493802b096e19dc4dc805501aa24b4041892901aa24b43e18055124e00ac33b84b7179a014c02c834304ae03c407083c50279020e3238445011e0d4c0258bcd11fa014c023813b03c22fc405383c90da20acc27983ff0142027443f83cf062203c42dc8083121e0f141f88693155a093c0e085cd0ba619a209ec05900aa012c222835f01aa24b43968929124e07041238693065623f409d813d013a0ffc46c890f070e284c1f2413d865623f42798373027a260a070c72d0f8619e433689b904021dbc3b6829710f211fc3dd839d0b71016602a804b06a6023c222835f01aa24b439689290f8612dc02c89270cee09cc23180af0566247c510840501c204241a182570c9210544c18419087a091c10081c0827b20ec21c8b1e81ab015402580d481e3249c491865b13721b0c4348a6b12c2201c2d2824a81ab1f7c09e405988ba0f441474055925224ac35c8927111a03c40ee82eb096e19dc06a8055125a0d7c047802f0da226242eb892b124e24a435c892d0f861eec058854303020d7c22281a500b20a120c0c3cf12450156496835f011e1114493802b0cee12dc4948463015e19145d4834d056617ac540843b080a060402a83cb14820c5c18a40d5925224b43e18445124e24ac44686b9004e1cdc46882dd01aa02bc5d482b3083a0f2a175c1a506d10b7601385d483e31ae43e087ce83bb249c32b892881e3249c495888d12521ae433b84b707360cc43e986ab00a617b438d8445011e17ac1cb86ff05d60b741ab8349125a10841b487b900ba06b4123824107b60bb417f80f10322042427e845703ba04740f88a370eee0ea41f340ad8d7221a405685b4881b25cc0b94197832e0fc2061c29b018510260c3804b047b19644908353011e12dc0f0813b179a1a1405384968187273c64a80c2815b249c11e819a8097249c02580ad0919101e4d683db07550f5e09985a9023e2f9a0aec87f07f205744f3422980a60f5a070c83b01120382113c7c30e86243c14540c3844e08a40614405811e00921f7c18b09110f3e53582f992c20c42154c6c30ad907ce49585ed055213c204bcc99190624b465b82cd081a293c2768097160a287c46d8ca5194e272417c879103e61102061cc95190624b44c0840701861c521e4c6e916d5065e0cb8920844f320c0b689cf190624b44c08407044e199a01fc3c5026e00fc44142a795fe258436185450afe05a437183db091e0a9a115c0c5167228cc11543a1947a094408d423d8a1a143c229422b847a27f45a8406596722e94032822b07410f1e49087db175906ae0c98aac832f065c0d58a40876b3254183870a875700c4296437983ce0e2a094c7eb126204a207acb39164e03d44914309884a340c05cc30911b60de405c844086bb239c30e40b987fa0d7468c80b90851016602c867481eb287c07a8ca5194e27243a88791111e12e204ac45501290e0e09283f0817319ac679400b8172002a1bec391001502e605c83ce83eb26040fa87890705025e276809686b31f541ac4367888a023c4dd4365861a19ca04bc5e9012d0cc649587d30bdd025e1988096863b201456b42bb8a9e0d9a04bccf3084a10cc17c8097088107ce4ed836481ef03dc178805304a60c7204bc39f012e340c4e1419f86fe067c1de8a23170a11b411e82bb03e62e8a105c29d16a60df40fa820a870732145a9437d860e0462105ca4f09da082a198c4e911b60be4220839f0cd60cc2105cb0504160ccc198846686cb0cc41cf40b986fe02e40624239882208e41b243799a3e101204bcd1f012d0d7668f872686a3347420243339a3a0eaa198cd1d012d0c2667c8d0685f334941e342e194ba1022166c61308110afe52e889884b3234412c4135804604d215ec35d124107b60f6892e835f06bc497418d878a0632024c6c50091067e0cf80c48553014c15f429b992a0c1c4c0409f8ff6027a14acc9507dd039e0738654851308740ff829484f324b44668764845f2d5c0b682cd045e106c0ce423d85122e32108c44705e107d6183894e83cb00644928021122a25bc0f241ed88c60d7c4be41e787920dec1c0819907120fc20a7c1e7029d030e64c80c316a5074612782a88387203c2b141b58c561f9a0d7c8c50d4106ae25b829a82872ce40a1418d8c7a2c420aec053046905162bf885d10ee2ef20a1c923164a1fb423d409b81363222087c447088a1c0205dcd1d017503161bf8518817f0f3c51140bb841607d2040cc83010102e62388382812f34943a740959a3a1c9a034c23d07e101262838a00805701240158069035624a2034c095009200ac0348925012e02e404b802b009212d449440b9925606bc02183b512460574494892100a2086439687c30d8602e204bc095124a00ac0248069012e010c06280530289025e49181ed018a014c0a240958056012404a81ab125102560158049124a29cc49580c50d9a050c029814509120f6c287853a811b2484057808c809300ac024809506660d7c19040958092202c57f89288093021c4928a73009101a649785e50de10126015892b0d561f4c43e86cd1052012428482e100d21d0c2f288eb100a18941a888c3061223ec2c14069805601240da892b0d561b343e9887d105203140298925012a24bc28486cd10fa01a4491892d0056)))) (q (q (ReplayFast.packedGroup 6 0xf1409b892704e6104c146887f0042081c4948805075a163c01f86bd087214e421a81bb05de069c2f2892d088e1f0c0d8824700c208fc50a81d90109056640281ba816f24a44938067125e04fc28285f90bee18cc0d38435125a105c25387c30872081c1238159047e063c50a8797016e081c4938067125e04fc21a892d082e129c28281a712521f0c21c8247142a1e5c11f8837010a07640ea880505de0d2c03040b79256189422c82271242243c23580b7011e0bcc0ea8084827f0f1409b813f1105064641b87ea83030f1409b820704e600a44d18275006a1af405a892102fe15a44f386770451033e4a1892f106e0eec50783c5040e2c2c1f8807f142a289412383f90fd609bc4b680cf010902de03880b6810324a4495875d189a30dc64a8aed057e0b84183808082fb03dc1ba803900dd05763cb81bd0872069c3fe414b82d205165e089bc827b04dc106842a82772a4c0c782ce8273222c1ae4127831e0a4a091c743125d041601c844281ef25941ba40f18b7e0fcc2a6846e81c301dc01f40dd92460f140998aad023e16a206bc9230266202c1e285a9101a203c08f87cd00d62ab206ac9930dbe2ab2060c92d04821322055c5090a51029e21b8926814300dc06b409d820e00dc1038a2b12a60cfc50a40878072248c103840d11c9020e03b810501b901be49183c50a4101b621180aa80cf2bdc0cc8284805700ac493405d884607b2025c04b1249015661b842e809724a449380550afe021c490805d00ce1114047806d06a6012c0368067088a249c02a8087124215fc49486450566093c57f89610811012e57f89610622061c368804b0dd208f2036c92700aa24a402e86c31256159c443880b00da246c40384170c5101b602a89271256221c49486c30592159c043892100ce023c222805d0f86095c2bf80af0c8a2ea4159834d04a61c644b08187096e19b433c80f700760f2c0f985a30f46015c26a86d880cf019c493892900aa016402e872d0f86095c361857f028a2bfc154816912c2248c31e818704020fac0e04067924e24a402a805900ba1cb404389210afe019c49585cb15fe25841888083030d019e494805d00ce013a02ec92700aa021c490857f125224b402e805900da172c57f89611602061c025865880db24b4152892700aa24ac306856680bb32144968927005601540438ab31242043449486c30afe2ebc02e806f196e2a84036809d15fe0aa432b835902d20a9c4b08b2719e6219462781870a8a2e140cf866d0f821b74115867d107e30dc63284c315da273c681820a813b249c269892280df0174496892700aa021c49089290afe016404e806f0106061a04ec92712520154361892b0592221c3e98067066225fc48d88230dba0a2a041cb0102fa012c47e406f924e0154494857f0a1a143c0da406780aa249c2bf818a80bb249c49480550b9501664058afe80ab0154043892080ab249c2bf8059011e111402a8929124e061c28780670c8e0d4c0418a8706be009c4b0809d00ba29ac0d385e115ce248c58181010d260c1413b806f0382094c1a383b905e62dd405083e2813b249c02a818700ce0164015850d0a1e258443f835f06a602c4043808f088a167c491809d04ee24b432c83c5014e1b4439a81010dd608d42a982250772014c2dd8139038a065455640a780b2019c493802b00aa167c49182770c8e24a40c38a8706be009c2d08659013a24b4329887f06a6020c0588087011e11145eb806f0772029c15c83e909e6021411981250ab201840cb40a7925a1f0c32e86c312c22a8c013887f088a277406082db04a610e4182841d121e052c2a983a5044a0f4c2dd85cf0c0901be4918927005624a402c8055030e143428783c500ce027449687c304ee19644b0802710fe0d7c22284fb09ea0ffc0b2812d1646243c1cc8aad0ab21a4c2dd89a51531019e4938929125601540c3850f0a1a122c02e80670bc204042a48ae680cf249c02a81870a1e1434494892b091601741af8417124e00ac02a81870a1e1434494892b0916167c49183c50ca6083c04c805d06be02c402c85d700ce01bc15c82b71262029c1db8549121e057447840a780aa061c27b8027124d01be493892900b224ac02a81870a1e1434245805d0f86095c1af88870d86029c03788d508c62f5c2578961154501be4958bb1014d019e0478445054a10845618bef00ce1ba41f882c70f9101761af844500aa24b409182a508420e5402e81a70ca6167c1078923078a01bc00f813302f6112449840a792521ae44938187016200ac2d9808f088a175c178806704a6107418089f500a6023c22289290bae019c0e2841f0d3502861868382813b0164091808f088a015413b864706a6082432c86a3126204940938083830e16cc058872a80df020c4964059924e15fc02c892d0e5a24a43e18055124e0d64361825703ee061c48789610bc22a8c1128653013215ec302405980b224a44938123088a11d403789270cae24a2037c395035a01bc49586b90dfe0f6c2bf8445072a249c02a835f054a10840d38123035a01bc02e8929125616341e281870ca6009c10781910c5610c41dc83d7010713f40d38421030e194c058820f15861e3c370803503bd016602a8929124e248c2b4865b0ca6069c2f285e10bc618cc2228059124e248c2b480550cb6194c2f281a71605) (q (ReplayFast.packedGroup 6 0x24bc39b80cc80e724b410181a9019a1d0c3a687a30f5e019c4c583a11266094c495849b125222345df4049869a02bc028892f006210e4492808f00f60f1400a873711a2081c0108837026e0834052804900a60144497892500f600544688137106e00841038737011e10e4057803d078619cc0d381a1037a01fc03b83f1014624a43e18073006a031c36586a700020322039c01d026e081c1e280b706c22fdc4418247023e05cc2b486510a82194c3d880bc809301243f58a0301aa00041588929029a1f0c03981a712f206f403f807701a60e5c07d821b020e0242039c137040e2bac04783c30c7e2434083807f02061a2c0e780730399035609b82070d960f0c31f8085020e072c0814091812213f2069c2870f0902961068137106e008410383c5011e0d34057892f006212dc33b8a4104fe1a9c1f883c30ce6069c0de80cb018e02941b0822d08c20242052c931014a05fc545811f088e095444140c991de1e1205ec59d0dcd02de09b8207078a24c4303817f0ad2065427f40a3807a04dc10380210ce606f403b83f1078606840d3805301d6075c4948137040e06f403f883715d61cdc1e2808f069a1f0c051827702361fac24288bd04a201cc34540a3826e20dc1e280af0736028c495888d040e0c6c0698bab0b261ea449b865101d1028e05182b10d322fda051c3e3006a254a039c78705f900f60298137106e081c1e2801d006e00f456f892902fe15a410989310002038c3e64015925e01ec21c80af125a2bac20188cb118e01cc10782710a12005413f84b70afe194a00ac92f125a100c10782710f5e14243d8879d0f520814057834d009a116c230892915d60a8419d808f092604cc00a812102e205bc25b85eb0d4e014c06489ed014617141238303050203541e6829903450056496833b092604cc4978403041e09c43d78509040a02bc1a6804d08b611844948aeb05420f1405b892d15d6083c102833b09260054099892f080609c428787b10f5202bc1a6804d08b61184018892905420f142ed89e704ee014c051859f0ca6035c06e8aad0af20efc29f819301cd0056099892f080609c43d7850f0a1a14244a680af069a013422d84610542272c49483c5011e005425b86a7019227b429685c5048e0fd4140811d03ce0ebc0bc4015826624bc20182710a1e0cec1e2808f0ca6035c0358579077e0374556811d0fd603ac00a40b7872e03ec25b80c913da194c2e2824700d606ac1404073925e24b421c807b15d602bc1a6804d08b6118419d83c5011e00c45618493026601cc2ed803513ce03cc06d817f01da064c08e843f173d01ce4968439067602bc56184930266112422d84610542272c49483c5069a02dc03989310fd603742d481e7024213641c684b7173d02de21c892d067602bc56184930266116c23082a113960f1412c85c501b227141238303146e064c0f383af0fd60e8c55683fb0346066c2ff86330e2e1e7437640a3925619b433c85a30a6101ee21c80af119e2c74466892d040e0cec1508a9100f604ec0514091878a04cc10f843906f20e02045c883026e081c0df81e70716254a028c925034a1114574404f924a11140d28ae88093059c05a89e6808719dc443857f046d00ce1b6849c80630244492402982b624ba00ec01d125e250c492401d8056081c0b08051124a022c4968737005210e4066803300562494045892d0e6e00a421c80cd003a1b243058928803b2494018808b125a1cdc0148439019a1ad40f2804f1786010c4928031009e022c49687370d6a2f0c0148439003a24a41a086e5061a0bec495404387e202dc021892b0dca24a2019c021006604dc1e28505141e2fac47b8001125215940bf85f90bba010c58580bd018e15bc4958049057902de1038161157900a6045892d124a01440278029005620dc0488207026e0f144a185330fd615941928527016d00a6045892d005624941038161004200a409b83c512f206f42b2892900ee0fc45f5844b008602f4063892b0dca0af2066c1a7034a087a05bc1a70785023609b81bc81172494015820700fa078a033c6770b1a0f02030c1c70d6204ac2a3828307c6053453a405184f6248413a892b005604dc49289290dca1284496404f86460cbc15982a1125e24b4492804f04ea0b2c495850907be24a2027c6d1056624bc4028925054224b4158820702c2121436583ff028204ac01981470d6a17e43d0892112521b94319892b078a010c430810502e900c6492892900a200ac09b84a1125a00c40d281a7009e0dac287837680a300c428a8050806700ac1038021026e0f14299856500e22c2a018c0610066118c4978743006223ac01481bb04fa17e41d540318d5624bc19e8743006217dc2fc8561125100ce0158033005204dc2508423087224b439684d6806701844948033055a019c1fd8551125a022c41586a28117019c01982ad125a2b242a8406792060dac156406180c2014649583d512420234057816300a20864066808a80c300ac2848137094224a41b8892c805300ac1038021026e0f142b283c2804324a4493802106be064449780290d7a060429b892a8043019c49780211252249c033892f027e14142fc85f70c6610d449684170f860f143128313044e24842ee890f08d6023c1fc80b712da060c0d982f3088e0562010c92b0696074412788371286) (ReplayFast.packedGroup 6 0xd7c01a81a7136e26843058928806b00542b8892080630d7c1d3857f034e1262012c0151242005c3e185ab12560d2c33b8509000a024c09b857f0cf6193c13085f702d6031c10881ba8037078c2bf8748802b0054497846306be0acc497842312fa249200ac017002a00f43778207124a0c7c0278057087201ec01080410ce6006c03b808c8037005c00a803d0dde2494027805700f6008421c80a500360c3c09b8207004a116c230831f078a02bc018801d07860fc40d381a100760d843f5803513ce014c05b404983d601dc0ae4041806e041c216403b8872081c0578a0302f6022c12386510a8200e43ce87b10dcd0096492804f002a00944668056804b005400d8925002e00f4377830f126224a43e18137040e0ebc035845b064e118418f83c5015e001404980210092143c36287bd0a36009401d81a7008203fc0298999089900ee09b80af002e0014049858d0a7212dc441803b14422f141bc4049802e005401e89250042006c1878931000204dc1d7806b08b60c9c23083c5009e02bc00280930bba17ec29c837b029a012410e880f154a0fd454d40498f9a12dc01d8a21178a0242020c107021613f41e18b0b085610e403f8389048625b201ec9250036005400b80050062247c494803d0a12146c536403d809e005400b84a700ae01ec21c80a5069a04dc10380af000a024c01e8979037a032c2e480a301f900f600a8017009e129c02b807b004210e4052834d040e02bc1e180d1007a1722012c1fd03f6085200dc04f002a006c46880571249006e09b83c5040e013c00a80af002e00140498031003a249415a801b1016055c3f58931006a279c42086bd10fe05fc02985690b8e16e42db8559096e076c223871f04aa06ec01083c2803700c40578015009e0c6c1968925026e0f141038323003600843d382b100ae10e4441802503421b2c0208035010613940bf4041815e0cd42428035085900965e883c309fa00dc06d401b809e00544668056802b00c4496833b002a118c155891e802b249400b801500c2087a00bc01700361cdc45b80608037005c4978463034e0ce200bc041003602bc00282630f5e1b4404980310e6e1d2c3a1892d12660cec1a6891f08c6118422d849900ce09c425b86a7004a249408480150522005c27e804d00d10106497804e8037248400d80670036248433b87af0da224bc231858d0312040449689351249006e00282630da2024c00d892f00ba249200dc9210cee1eb43d787a30da21cdc3a587430bee24b42ee8375067601f42518039040e055426284e702220284194829107e10016028892f009202742fb80050f46074c2af400580a224bc04e85e5124a17e42fb81a70092099c49580a9125a001400d802303d204c431f843900820144497809d0bca081c002815500fe02a409881a7124a07a431f84390b4e107c49685f90092248433b85090d3a1a0c3cd879903a6279429285dd109209b417287d880832aac0678928800b02a44968051125e02742f289250bf217dc02489210a1202f40208005125200843e186330d0e09e455d84c1061a29641c287930f2a0f74258404180a224bc04e89250bca02a449688370092099c495834b040e17e42fb81a7124200c449487c3141e0fc4066843903020f144868137041a031c3f5807f0c7e053c020868b079a0f4409e81f9022a0c2c19b40cd803a0124133892b069600dc0018051125e02742fb85f90c66249441b80a9125a081c4908677078a04dc063806310fe15a407b8483101a1a44161869307e609ac57140c78c660ec4128893102f9018e0b98adf00c502f6028892f013a17e42fb804912422fa449440a9813a0144201892e813b012449085090cee029a039c43915d604dc35e892d02d61fac46680e080930124492404d887e102c0d48b9f0d2e202c1c486388093023c024834d015e01444978207002e015c496833b054201340db807d08c21a9403080730e961d0c3a687af00ce24cc148827105ce19cc25b80a907e204c4034843f081606a421a8b9f1016079a039c0510092087a034c0af040e0cec03e86a5069a0a840478b430d9600d45ee4061925a100c4974057925224bc1a68837002e1cdc253821f019a015c2fc85f7040e023c05786330d3e0184189880d05c624ac3ff811b0762111c09582f31536262c0e3831b15c61a941b24061925e1cdc1a68837002e129c10f80cd00ae1a7c2fc85f7040e023c05785dd121e24cc1fc83e30256071c03080af0139018633980210c021ad4374831b05421254571848f061a2cec49540578bf217dc4988207015e1a7449480210c661a4c1e2813702fa283c2ee83f907c602140c881250c6a13f45998212802f24bc000801700c21cdc10f85f70bf2177402b807f00fa01a40008933121e0ac40188247125218cc1b0823b09a2094c49585230db6123a034c6651251018600b82b1106e081c047834d015e24bc496833b00fa080c3528069125a004400087430e9a1ebc22889330ce601842f2861503c2061a034c21f02aa151c421806905a9015e39b8001040e02bc01885e50bee17e40aa85dd121e24cc02b8207011e0d34057833b0d4a151c42183f1140a09341fb8a6e80af28ac103834d16161cdc1588929004209343e18633092209e451680570eda257a00bc2b1002e000441b808f069a02bc49781a700e6))) (q (ReplayFast.packedGroup 6 0x24a400a808d124e0054058892d00fa081c284892114561434287847d013a10d409b8079008e000449286cb11be19cc0c6805e811b2a74046409d813e24a203cc929124e00641fc850d08fa2bfa034c3550fb62b52023c929124e011c150892c808f0054286850f08fa2bfa013c90f0031008e16286a50631007e00e80370032012c2bf83e1003d007600e80230032009c00c806912520d7c20b89430621009e4968427004e011c22284bf0dc20a9417a4027925a01f421382ab0676009a034c01d0afe1b3400c825b059218f449480398846221c5e0855d007201a200ec01d0d8624a2037cbaf15b10076494806f003a24b400c81a500f21cec2228423014901e600c81a50622000c491857510d218b4050406f803221fc49484d30c86108c0cc857f0295007649580230032109c03e801d00de066416c406f92520064059857f0d8600640258427034a01bc40589bd02d101be08983bb124501a60a28854803b0cec3e389290d86151400e87b6808f006436687d309122c64508892d0f8e109c03e8026806f15fc00c804b0ce6248400f820f01ad007e0d285f48033006400f80031246028c494401f816e24a200cc0151246028c4944015802a24a40348925125a00ac03e820703c5005649480b7125201a44968015124a081c03c8019003e151c4218921017a078a00ac015125a01a44944015802a02a43784015996e24a4034892d190a011c01b8c370152249432b8b6114ae29ac59384770d86198c4328cf3060e32542bf8b39002a313c4958baf018a19ec053829f077a288c4908ab30cf219b45bb8353011e2e94576867d1a0608bc1b7829b149e13b458280bb13860ed40338a3f07e2067409989cf09422d4c0678724808f24a4034892d015224a40518069125a15fc00a892b172e027413b8657124a1f7c33d80a7096e2f34023813700de035436588df076604fc339409d8afe19ec4904067849e02d4483898a802b24a40418923002a24b405489250d9a04dc25080a704e215fc04c86790cba295c06386ad000607c41c740158d9a019c04e808312460054063409d9242027449680bd00fa020c491820703c6249205ec3210ae1005e00b804b0d8d001e00380bd06a1035e5a2836680cb01940a14035924e00d4497405986be016206ac4230a0a24ba069c60d14ad03460fa829a819f012c29740cd8096054a003c44107fa001c1cf403d807a24ba010c021125d02b6056892e8197101c4974097800e025a063c31d125d02f60038332813f027c49740b78b9624ba05ac1d1125d02ce00380f8805f001c01740a9880624ba052c00705b5028e06f892e8143001c1ad409d8dca24ba048c3d9125d0026004892e811b2c5c497408b81de24ba043c313125d0216501892e810714dc497407b800e2c02039cb2d125d01ae557892e80d32a7c49740678baa24ba031c773125d0186003840e80bb18bc49740578bb224ba029c5fd125d0146408892e809f231c497404d919224ba024c737125d010e3fa892e8083204c497403f8bee24ba01ec0df125100ee1e2803700c6147412889308073248c0cc8b20806732640f780f48063248c01b8176800f24a4003880515fe249a013c12705a50096211835f05a2248c0b2801a800f001c49240218cf214d200ec3550cfd006e4918207007d001e4a1892706be001c564892d004e2a7c494401780960c82002c92712c2000c4918a6b1251000e4938929006224bc402801512421424018892f006a001400d892d0006138c5f44003806224bc00b801b125a06bc25387c3124a007400a8921027214240018035065e02d405982070cee00140c883c5026e00942bf807f00ee2e04234868b04c209a431980410982177451283990066000449880728037249400a89210a12081c03e801a8007081c01d8031125e005c32b8181000601f41018403100a26b440a8249124a111c09a803c800700c4497801512420014496800309c6070c5f44003806224bc00b892d094e1f0c32b8137040e00ec00e8015124219dc2848003101e203402181ff0afa128c362856b02fa045c27f8937007224940d388a10a1600840674043925e20344ef880b026e081c33b85090bba249449b85050092194401f4003806224bc00b892d094e1f0c32b8137078a00ec0c08207003a005449086770a1200144928021032220dc01a800300fe01dc34582690082010c00086bf0d9624c40428a2d0ab218d428b84ac8087249449785dd044224dc138865100e5000e00a89210a1200c449786570076005c4928035106e00841a5892d094e1b9409b83c5040e000c0ff821708ca1b142b580c706ea069c01c80631615000e00b8031125e249441b8657007600840c0801512420014049801d0006000445e82890c81000e492892d094e1f0c09b83c5040e19dc3658931010a1e5c4868a0f161618d421c81bb000615a431085910b2e0994110848101e21afc34740418cee07fc10b857d09461b142b5837509fe12cc043403d80760cec10389cd0a7900ee00a89210cee1424495803b007a0054490801d125619dc28483c7121608c4021403d8d9a248449584ab0fb6261438282df04bd00ee443892a806b17dc0c440318096118c00a89210cee142400b8035078a108c1af81370afe2c8412382b3006220e4453864f124a05ac34f8928806b012c10384630846) (q (ReplayFast.packedGroup 6 0x1cc4944003800e00e40138061124a00040028021111a002c00b80030026002402b804f165e0144021803f002a111c03884bf00321424487892107fe014c2a989290f86175c35c87bf001a16bc2cc8554801b181c5fb814d02a20bc2004c0170002001c01c800b000600bc314892880032494495800b002e0f140018013000e00e4013800900020d8449487c30096013c59780510086013400a8447029a054403f814905e2016c04980c91241002603a80051672004c5b8837d0722001c01382230c4e2e140048ab3047225ec5d184e10cfa2484086801700ee002c006807901ca007c36581370942320c6818c4f040e0f1404a8b27004606e401b801107fe0d8c0b2825d001e24a461b86350a1a243c3198baf139e2ca4550834516a6019464a80c300662bf427684e9085e17a401e4011800e004c01c80270012005c09b84a11242002c495800d003e1b2c103800307c60bb40388aa701121e5c21c80d5037601542238353004a093c179830d0c4624a4349804a8013004c00b80770016001c006801f0d96009c0018509006a002400783e307f60114494400f802e04dc103800b078a000c003803906c6059412e89290c6a012402e804b165e04fa006c00d001e00440048606802f01d44914013802e001e003806d1251001e4968923086a004c0038aeb1249004e496804700262494490800b124609dc1a987df00be04dc103843500fa0054365806b011e00b401481c906c619cc03380310039004e02389210016248c13b8353125a1f7c09b8207086a01f449280150d9601ac0e4813500260d8c0b281eb00760fc400d806300b100164928929000a00ac49680390f86011c4908a730432023c4958a97093e01cc034850f0a1a012c020810f030a076a015c925005624ac0238a72805700ac492807d086a0054491806f1251012602b87c3009100160058005003101de03b8a0f002a069c06a40798d961b24038812907c501ae1f182a313ad00f63a884eb00d50026004803c808f0024023405d8012017200cc009003101d6004803c80e70024043402180120082014c0090051009e004802680cf0024033406f8012020a036c009014500d6004803480d7002405c4063801202d2030c009035d017e00480a880b30024288405780120c9202ac00905dd014e004808a80a300244d6404f8012087a026c0090109012e004806a809300244ac892e808b0024031404380121c02020c0090d6500fe004804c8073002402440318012010a017c009007d008e5b88925170a189c01140099252249c32b8008803f1f0c49440098016012c00f892300da0d7c0048924803f249c494802f125a007c211800b06be249449e83ce805f002c0598924804b1cac339401f8016250c492401d878a08cc096812e802b04dc1038a8f1219002e49486c30016248401780408017002c4958015015e0d3c4948041124e002c495892515fe1b0c017872b003900560208927124a00544948059082e005417c8afe8017249c086800b167201140208b85124a21fc00a857f04b633cc01283ef0582012c2b3818b0d9a007c6818c9515662dc45e080c505d2189c0d280d3017e25ec03d89891746320c5508c3909c20fb4519806f175e05b41c982bb012d00962bf8041124a21fc3668bc1034a108c222806080170104492802b034a00e449589270afe24a4436800b004a1aec491863d084600c201cc04f124d00c6018803914c9013e4928a73009e249402081a51016108c028844500c1014649280410846201c40485011016005449e83111251013e57f8928803b258400e40478a120062020c927016e24a2017c927002a1f0c3078059005e249201bc2cd1572046200ec01d006d00962bf855a801721f42ef40099246081c012802f056e181a003c04b000e24b449380270199001e0258927000e009c066400780be33cc49589290eba31345d7802b154203141bf829f112a2ce405f8b77170a2494020800b0d72012c493832100a2321400a8095000602444908ab3021a08ac2618401008e293c004829b09da013c36789cb1a062c140568b27011a0ed405c8007052a2d841748054809f014400a892700960c8449589290d72000c2bf802701322a8c21887ab05ee219402784af0f761f04029400980a2005449589290096000c02b87c50011017e4958929009601cc49340418096249c2878018801724ac493804b125201cc679833b196e24ac0258927008224a43ae8c4d175e00ac59c8aa1001630dc26d8895018a02fc5bb8081192a2bb402887cb01562acc490810d170a08ac26189cf053a0344276878b124a0064056802701622c9c15780cd00f20ed4184829502be017c17482d7040610d403a85470c0e24c4421836300350106494833b008102560018cb6811b24ac494875d189a2d4c61b89ce80f3321404d40558b160152014c927064224a400186b901950026493857f12521aec0138aa3064202640048927064224a409180570f8200a2028c04b00a1017e2c5892480a3248c49480ad1255011e642892d060e0462003c8bf09d201cc0038cf3012901063e58056804725ec0374015925200541548922802b24b400a804b084e2bac4924015808e24b403e820700f2249c09b80a9002a0cec06084c9048a249436588df0ce615fc01180b1015e19ec490402780a201040134015924e) (ReplayFast.packedGroup 0 0x249c00380010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008000000004080001000000000000060008010000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008000000004080001000000000000060008010000420000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008000000004080001000000000000060008010000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 76, 87, 101, 102, 156, 175, 182, 219, 231, 235, 250] 0x400088008000000004080001000000000000060008010000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
