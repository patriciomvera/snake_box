import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ae15c29817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc558a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da3746684d)) (.fork (leaf 0xc217c2b81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e61d439853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbbd702de)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b617c2d853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3545a875)) (.fork (leaf 0x19224444809) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ba354668c5)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69893)) (.fork (leaf 0x1ca1d432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca12422843) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xea1942a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcad8e240)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc21642b819) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043f841) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10e1d1)) (.fork (leaf 0x1021842e851) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1f23a473869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f2fc)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232462889)) (.fork (leaf 0xfa1742d81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x112a23)) (.fork (leaf 0x14224447889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb2d5e2ba)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ce19c23827) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd259d338)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e638c59873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e440879)) (.fork (leaf 0x1d62ec5588b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e2344668c9)) (.fork (leaf 0xbe15c2781f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6a054)) (.fork (leaf 0x1422644a889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbfd782ee)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10e1c5)) (.fork (leaf 0x1b616c2581b) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10d1df)) (.fork (leaf 0xe21bc2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da3ac728e3)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xced96242)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c631461883)) (.fork (leaf 0xf21642a849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12622c41803) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b435865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1da3ac568ab)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635469853)) (.fork (leaf 0xea1a432845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1de3ac7186b)) (.fork (leaf 0xea1cc32835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758723e)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1742681d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13625c49883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021c437851) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb6d66234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xba15426845)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021e42c839) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd5da4346)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x10817b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c23646a859)) (.fork (leaf 0xe21a432829) (leaf 0x10de14426))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762bc5582b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x5b036)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39462865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbdd742e6)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa334648c5)) (.fork (leaf 0x1b616c2984b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13623445883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2fc578a7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xee15c1b817)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x121892)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023045e8b1)) (.fork (leaf 0xf21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043c861) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c578a7)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae35469893)) (.fork (leaf 0xea1b434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12222408809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1d439865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11f80e)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d636c668cb)) (.fork (leaf 0xba1542681d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16228448889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb4d62234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be35c63897)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622a452889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021e43b839) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd45a1246)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21642b855) (leaf 0x12689c))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3783f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d61b43584b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e234466891)) (.fork (leaf 0x1be17c2781f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c63867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11e80c)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xba16c2a84d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2444788b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1de1bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be3646b897)) (.fork (leaf 0xee1a433847) (leaf 0x105603262))) (.fork (.fork (leaf 0x103145) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3ac5686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd0d9a244)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba16c2984b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca1d436865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf21d42a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x120810)) (leaf 0x17a2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da344668c5)) (.fork (leaf 0x10915d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2644a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb8d6a236)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21a433865) (leaf 0x133836))) (.fork (.fork (leaf 0xb212423809) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c4778b1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ae15c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x10317b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc5588b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x4e01c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3b472865)) (.fork (leaf 0xf61dc39853) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbcd722e2)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a31461845)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1922a444809) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1942682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba36c668cb)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c69893)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ea1d432835) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xcbd9031e)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21642b849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2022043e841) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13583a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da394568a5)) (leaf 0x1da2f4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021842c821) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10813f) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3b4758e3)) (.fork (leaf 0xf21d439855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc4581300)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b6334658c3)) (.fork (leaf 0xc21742a81d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1a224447889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d6394718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x139842))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11a804)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1121ed)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x123816)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21642b855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61b43582b) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b45582d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c234466891)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644a889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e61cc29833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc0d7a2f2)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023846f8d9)) (.fork (leaf 0xde1ac3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1a433827) (leaf 0x131832))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3ac668ad)) (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x122814)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a632c61883)) (.fork (leaf 0xf21642a819) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1de3ac578ab)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xda1341680d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d638c5586b)) (.fork (leaf 0xea1cc2a835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc7d8830e)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346584d)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023fc778df)) (.fork (leaf 0x1a626c49883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c434851) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb7d68236)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xea1942a845)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e638c698b3)) (.fork (leaf 0x1021f43d83d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6604c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61dc39833) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11d88a)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1aa33462845)) (.fork (leaf 0x1b616c2981b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1be36c6b8d3)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21642b819) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x20220438841) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21b43584d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1a432825) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x15222414809)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1d439835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc658523e)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1742a81d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023f47a8ed)) (.fork (leaf 0x12e25449883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x108a0f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb5d64234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021e434859) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd55a3246)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1b21642b855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043f879) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61bc3582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233448851)) (.fork (leaf 0x1021842f859) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc2d7e23c)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae31c61847)) (.fork (leaf 0xba16c2a81d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce1a433827) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae12423843) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd1d9c244)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b61742d84b) (leaf 0x128820))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635c69853)) (.fork (leaf 0x1ca1b432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1d432835) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc9d8c240)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346288d)) (.fork (leaf 0xc217c2d81f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x5)) (.fork (leaf 0x1aa25449815) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea39471865)) (.fork (leaf 0xf61d439853) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb9d6c236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433829) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023c4768b1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xd8daa248)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x12581a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xc217c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x87)) (.fork (leaf 0x16e2644b893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e61d439833) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbc5712e0)) (leaf 0x3603c0600b11582a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19226444809) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43282d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3946a8c5)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca19422825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcb58f240)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b21842c857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043e879) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61ac2582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2b45288d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021842c851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10413f) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1f23a472869)) (.fork (leaf 0xf21d439865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc3d802fe)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b234464889)) (.fork (leaf 0x1ba1742d81d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16224447889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb355f2bc)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x10d1a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10e1ed)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd2d9e33a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e634c59873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61b43584b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233464851)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x79072)) (.fork (leaf 0x1722644a889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61ec39833) (leaf 0x13c848))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc05792f0)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2344580d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1bc35867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ea3cc728e3)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1bc34867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcf597242)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19631c61883)) (.fork (leaf 0x1b21642a849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14622c41803) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1ac3284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2ec578ab)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0xd219422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xba1340e80d)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ea1d439865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc758730c)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ba1742681d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a625c49883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c436851) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11b806)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xda19426845)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021f43d85d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0xf21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xbe16c2781f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5d03a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61dc39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11d80a)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca354668c5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19626c45883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1111a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045c8b1)) (.fork (leaf 0x1b21e42c857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043c841) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21b435865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ee39c5b8a7)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1a432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1322240c809)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1d439855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11f88e)) (leaf 0x17a2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10ea1b)) (.fork (leaf 0x1a22c448889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb5563234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be35c63857)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722c454889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd4da2246)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xb215c2a819) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d61b43582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2c45688d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e234466851)) (.fork (leaf 0x10aa13) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c63867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11e88c)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1742d855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb155b2b4)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be3646b857)) (.fork (leaf 0xd219c23827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1dc33857) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd159b244)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19a324628c3)) (.fork (leaf 0x1b61742d853) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda1ac2682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69893)) (.fork (leaf 0xda19422825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1d432855) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215429845) (leaf 0x120890)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da374688cd)) (.fork (leaf 0x10c15d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e470881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da39471865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb956b236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433849) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x104a07) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe17c2d857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5602c)) (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da394628a5)) (.fork (leaf 0xf61dc39833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354628c3)) (.fork (leaf 0xb614c2581b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x11e23445883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1da1b43284d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1da3ac668cb)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b452825) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21dc39867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x121812)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1b21642b849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2022043c871) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2dc578a7)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1de3b4758cb)) (.fork (leaf 0xf21d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4d82302)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d6334658c3)) (.fork (leaf 0xc21742681d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1a224446889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb4561234)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x720dc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021e43b859) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x123896)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xb215c2a849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3d83f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x110619430))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c234466851)) (.fork (leaf 0xfe17c2781f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22e44c889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc157b2f4)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19231c61847)) (.fork (leaf 0xc21742d81d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2b44680d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023846f8d1)) (.fork (leaf 0xde1ac3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee3cc738e3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x15a29416825)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3ac6686d)) (.fork (leaf 0xee1cc33837) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x122894)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c632c61883)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x115623444))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1722dc5a8b3)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d632c5586b)) (.fork (leaf 0xf21d432835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc8589310)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x10815d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021c434831) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb8569236)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4778ed)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1121bd)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e638c69873)) (.fork (leaf 0x1021f43685d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646a859)) (.fork (leaf 0xf61bc3686b) (leaf 0x134838))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec558a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x6704e)) (.fork (leaf 0x1722644b889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf61cc29833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbf57723a)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2444688b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xce595242)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(bitC h 29 1 2 (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19631461883)) (.fork (leaf 0xc21642a819) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x20220430841) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21b43582d) (leaf 0x114621440))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x17a2ec568ab)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469893)) (.fork (leaf 0x1ca1b434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x1be27c4781f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1da3ac5586b)) (.fork (leaf 0xea1cc32855) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc6d8623e)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f47a8bd)) (.fork (leaf 0x13625449883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021c437869) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb6565234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x20230440841)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021e434839) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd5da4246)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xc21642b849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043f861) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2c45682d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021842e859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e23a473869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc357f23c)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232462889)) (.fork (leaf 0xba16c2681d) (leaf 0x12a824))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10d18f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb255d2b8)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce1dc33847) (leaf 0x106605262))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2bc53827) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd1d9c336)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21b43282d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0xea19422825) (leaf 0x130830))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1d42a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba15429845) (leaf 0xca58d240)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3746688d)) (.fork (leaf 0xc217c2b84f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x85)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61ec3a873) (leaf 0x126645274))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba56d236)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646b859)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd95ab248)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x206c3f944799186082223bca8f06da2be41b4447590d226f21b6c36d151d11ce12485f288df166c549446386220c2c1034451898e133c04e84f504150c5618d831488932a1c32a87650e6d110e11c87970d761ad221cca930f2e10d65188a1688631b643aa442f84721aec37b86b48857106c20b820a88471bb41e8440592e625d410443fd94a62a4a1fbc5d70b2d0fce4a28949153d0fb647b83ec87e324e44998a9e87df0edc1dc820683b7076c46783ed91f6083218ac315040d0f4636c89750d690f263af8b290eb10f1e3408a8501f20f0e08c811b04150efe5208a310b390ebe2ec85968713165c1c3c3b30762081a0edca911196076c467438587460e7c103437d874e0e94103437189161264451892c86bf0dcc1bc820a86af3c4c79142a7854e35c21a9c2a71add0d0e1538d6c86830a9c6b5433b854e35a20cfc19f19110cde0cf8c868663067c642432d833e320a194c19f190109a61348c7a860f09a463c430584d231da181c26918e90c061348c7284fb09f462e42ff84fa316a17ec27d18b10bee13e8c5685f309f462a42f785522ffa17ac2a917f90bc61548bfa85df0aa45fc42df833a2f72151c2a317990b661518bca854b0a945df42ab854a2ef2149cbaf05560a4c5d042d785562e7216aca830dc10b2653f86c8858302ac248810a85730eb410342b78da61d7215aca8f0aaa0ace1768364855f1d843608734855b088433d88af0ced0a9e6b280011acd0a86547805506da012c087402b821600ac088429f8116020a14bc97712f20822140c347006a0d3a13ecc510472314a134cc6f18e205b60b68a88849b317c56b8c60833f31f411f8c7e81ff03fc614400b801630e4614824d00160a6c1548c39033e2fbc5ff8c11001630ec60c8c22849b300c5678c04833f30a45f28ac717cd002e156819f0552300414d8bf3054e2f8c1518bd304fa09a41408297053e09340058f211e3e2d8a005c00b16e109361268b7e853f0a7c5c44297852e2e5a140c281174d09a61348bb684fb0a845e2419f85520a6c0ce82a3054a305460b8c03180a2ffc5f78bf117ca2f7c5e68bbf055e0a4c13e8b9f17422e6c5c7819f17190abe5d7810117510ab660c8c2685570aac5c5821317190aae13e8b8e85532fd411e8bf6853706741538be0833b0aa4155829b052609f45d88bb317562e7c5d08b9b171e06745c642ab854a2f02154c2a3179d0a9e15382a505422f0a153c2a317a10a965dc800317750a8e5e3822117910a86134829b176909a6140826917490a0614b828117290a5e14f8297170d0a7e14f82a11e3e3c745b042a180162dba14fc24d16f90a6e1348293174509a6140826917250a0614b828117090a5e14b829b1e3a3c6c5af429b80162db214bc24d16f50a4e134827d172109a6140826917050a0614082931e363c645ae429380162daa140c24d16f109f61348b8104fa0a0478b8f1516b10a060058b6684fb09345ba426984d209f478c8f1716b509f60058b6884d32ddc126ca8116e5002e53e8b648013002458a800a84970024589800a84930024588800a848b0024587800a84830024586800a800f0024577800a800b00145578006847f00145568006847b00145558006800700145548006800300045538002847300045528002844300045518002842700045508002841b2a0c53f8a9a84172a0453e8a98841329fc5418a96840f29f45408a9483eb002c53d800883df002c53c800883d329b400541e393fa002a0efc955001507764a9800a83b7218400341d9906e000a0eac8310005074e417800283a320a400541cf8dd2001a0e6c6e5000d072e34a800683931a4c00341b38d22001a0d8c673000506be3348006835b198c00341a38cc2001a0d0c64b0005067e3248002833b191c001419b800e19040024195800e18f40024193800618ec0004191800618e4000418f800618dc000418d800618d4000418b800618cc0004189800618c40004187801218bc0054185801218b40054183801218a400541818012189c005417f80121894005417d8012188c005417b8012188400541798012187400541778c3200220bac617001105ce309800882e317c4004416f8bde00220b2c5eb001105862bb800882bf15d400441598ae2002209fc56f001104f624f800882770c1c0024139860a001209bc30300090496180800482130bfc00240df85fa001206cc2fb0009035e17c800481830bdc00240bf85ea001205ec2b3000102ee157800881730ab400440b78556002205ac2a9001102ce0c580048163062400240af830e001204ec185000902660c08004810f05fc002408182fa001203fc17b000901f60bc800480f304fc00040778276000203ac139000101ce09b800080e30304002406f817e0012036c0bd000901ae05d800480d302e40024067816e0012032c0b50009018e059800480bb02c40024059815e0012029c07d0001013603c8004809701dc002404780ea001201ac073000900ce0388004806301bc002402f80da0012016c06b000900ae03480048053019c002402780620002012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x7060e08a86837706ec543407b800601ea0dbc1b7150d06f60de8a86837f06fc54346b584721ad2129c2531511095612a8a8884a3094454442b1800e0ac212bc25715110d9e1b38a8e8e2f1ccc54347158e6a2a1a389c72f150d1c461258a7086df0dbc547436586ca2a3a385ca1b15251c0e0048a768dff285454946fd8fee2a2a37bca1d15251bb650c8a928dd7285c54945998b322a4a33bc2210ced186e3f98a8a89ff1fbc54544fb8012186a17ec4fb09fe2a72178ca870de6275439942a585fa0a946238c3f187a048454242a585e22a1460c8c1d054a300c0658c048ad738b42b58e2e8dd32a2c3f88b330fe906e60dc8a86863f0c7c192820681a717840b5826881a3034c06882068dcf249c5a2892c8dcb32fc3b48cc0856f1d8415b46e1879207343b2820c8dbf27bc36ec9bf168e26e2336c66d1759128e2518ee68db7128c77242f185e230ca330c66117b1194e3298be88daf065c0cc82b88dab279c4df46d384be097410582cd0c2a0d3a368c30d151d1b2654480ab0532093a363cec10ace3b0a35cc22b15b208ba359c5610a9e2a72356c84b11a50dee6ed837b1bb91aae71688fd1c5d074e49481d30c051aa61a380df06911a5e439832112511a56002820a8d27352c1c58d488d23347c6818cfa8d1f242454f468d950a03c456580ee8d17206c3f746878d421fba342c2ed09d91a0e1a78ab306951a060b48a888cfb28ac5128a9e8cf32a3c186848b0c7119d616885c1098d19ce47c88f5153d0fde1fb8a928ce30b3427a84ca8cdf2a1407c8ab301e9193616885af098d136654480ab0bc2093a219ca8904b6095a1c5c81f15150dae26c8a9285eb055c2c642df886623f454842a986d62a3a14dc70f0e22082213ec533098d09a62b28632849b084c326419f8e161c0c104419d915e22ac104410f821e2b1408a40ff8832105454e40fd9bb60e2c6ee40d592562d24493400b849a19bc0cf8269054631b413e82f505be002c0ce829b0552313461e8c4f1806306407e8c03187a2f5406a8a8481fb2f745f880ff180630f407e8be481ff2ffc5f68bfd1826308c07f8c3485bf0b7c6068c1918410bd660c82f5184630dc0058c4e8cdf197c64b424d995632a43378c99049a326a337c2a318d20c1c19b82ff8cbe3252151c2ff0cde0bc461b82a305ea3092337cc4b05e230c46148c49187e2b4461e42f18546306461042a585263022151c29305be303a149c2f10cde19c415182a50cda0a4a338c66117b519be3298bea8cdb2ea40308baa8cd7355c0038d588cd3364c0028d948ccf36844398da28ccb397c24a8e5c8b673adc2a38eb88947128c77185b31dc1128e2518a928cc73c0c1258f0485ef3c2c0048f0c85eb0b7c60982f70ca60a6c5f742df85ea198c33082de8cc7194c5f6466197aa2a1404b8bd68cbf322c5458713191919766c382f31b09195e12f822b011e2a12127c24f151109fe687827f1a21194e5f280ad17cd192e173831f0575189654988ad0c4919260008313058a0aea323c43104111916548864516962342322c8c9152107363aa81cd0eb117c654485e10be2190e54485ef0146082a2f8ca8902c617c2320ce2d1c5e10744878a9085ab1d543ac816d039a0b5231fca93142a2d2c50d42b987520ae212cc259151118f6038806b045118ee4dd8b35138118e6547835f0416015423b46379526294c4b68a148c6b101c06b840c8c670bb4271463192ca259c104462f8e622a1a316ca8f092218ae02d83648c531bf4545461584b60974130820b071a185454e462783ee07e41034623869e0a0426784c70272188a312ca2d12ba2872311c09d04151886404828b150d14b629685371539187e4008805150a2a1c02280f28c3b2a7414a825b04a9186612e814f045d185e0b4824e8c2b14b41c7834e8c2707e4041460f8a6a131a306c4f509ee082a305ca8f06d62ae41b746099126227410646079522233c5a188d08c0b0d7c1a4460391962a422f9c5af0b4117c612e82568bdf093c12a80810bdb097c10545eb93aa276416883468bd3202454284690bcf025407845db87da10242e8c90b122208322ddc35f06d916e64e68867137516361148abd0459162e0a884868b0f13dc0a884ca8b0713dc0a884cc8aef0bb454744b7873212da030c061151d15d63bf877d153d15ce03f820a88f3231423c403980722a122b8c865041115be46188651251128e7708ee3094628cc548456d8eba2c643ad456b920a2404106456990ce25dc4dd4563908a157e2e083d88abb25c44b7820886d30da45474559998a336a2abcd0f04c634422a8c8d31521146635e86b48a2f3b2c1228ecc883b38b420e8e2e8a27083442488d28a1f0e642cd45079586043a282cdff1c29140e73482411cd5137e77684de89f316c42cd44e1960a1672250c4a11ded137e2508ef487bf0f7c54844db8dda1b6422144d98b3e2ba42cb44bf949a208453b44bb8df626fa25bc5af0b3512c63c786b487bf0f7457a83de895b1d8c3b38a9e8953091425444ab9d3a13e474f44a98a5613c42a58578894b2a1c39e87470e61128e77085c31dc5128677882491de5127e3d487a70411126e460849a893b1bcc4e1449b917e082224cc755165a1d5a249ca45149e2a7a243c4cb15ea133223eca9303f611f223fca8b0df61fda0edc1db152111f62d8859c88f7) (ReplayFast.packedGroup 6 0x5544178199037120be543853b02aa0b1441581b8905b1c1438082089057065c10345638ac62a42414c4890192115237cc6f90dea0822413c6510499162e01d85e6875b0eb4066858a904b0d24579834c90472a2412f80a304a5208637a8518903f2a4442587dc9033257c4b08208902f210c30848158bb2179437f42599512095c56482588b8716d42e186ea90231bec4e789c28bcf2a1414385e68ceb05542a28674901f20543ff8738901b0bac395480b840a080c1034805950e15140aa81b715c206e23fcc09507b11fde1688545068d1fd62d785a08b1702a4044858a8fe72a1c143814903711fc65498a2d12c61baa3f7c6990ced1fae4b4896b04111f9e438892688d724ec2358a908fcb24ec49b8a850a7601141a447df9c7238ec20e8e211c0638323eeca91126e180a3edca8b0dde200437e47d995161c1435284fe8b9713cc2e584ec8faf2a1407c8abf01e51f562f0816909c51e6e7408e92868739dc72a83428f1b38c4721478b9c12388a3c4ce091c391e1e6f08df68f0b36d46e5466b9b6a3742333c66b0ccd1dfe68a8d288efb3454697477b8d9633fa3abcce919fd1d4e6748d048cbf197c66d42f985f232da349cc9f196d19a617c8cb08cbb327c658433b860a1e2c7194305860a1e2470f4305860a1e1c7054305860a1dfc6fc4305860a1a4c6f1430585de19a46e642ef8cba0bbc182833b1af5197632e8db685df1d4c177877d1a811d4e3a8877b1a551d463a687571a2d1d3636587531a011b2e365875119d51b2e32f874d19b9187657485ad1512169c30e465f8652197c663432985f20ca4659429f8442004c1be829e85f30c0417c8ca0806f003c006821300b6118c01b466395161c1440d869d0fdd12c6380896104721b6435f84b08b67298436542d794d61e12149c293185a0b5c3318c4486030a4c18085b3185d128e3c684a28a2f145c3cd47d38f1a1e6a3e8ce9b1d511f3e74c8ea88f9b3a6c75347cb9d323a9a3e4ce7d1d191f1e73e8e8a8f8b393432947c39c5638fa3e0ce291c7d1ef67158e3c8f7338a471e47b39bfe385a3d8cdd71bd91ebe6ec8dee8f5b0d046e042a79a6a0a9a3d5cd37054d1e966858d208f47343469147a199c633d2005c00b19a51e7e0058cd085271e7c1498c0a8f3f301c60f42f79df60bda19bcef905ed0c1e77d8efe85ff3be477f42a3854632ea16cc2a31971002e151800b19790a9616c8ca285471e7c17f8337060e0a941518c6a8f3f0b64653479d85b2329217bcefd05ed128677784a089473b7c251479b9dba128a36dcedb0db51e5676c86da8a2f3ad428b478d9d66145a336ceb10cd91996757866c8cc33ab433046539cb6194a1a9ce5906a5140e72b85030cca398a281c5031cdd1e2e70d87899c0e1e1e6fa877f9bbe1a4e6e486698cba36ca1a0cd8106810cc66bf8330865b35f419646679af20c1232ec33b0cce19a46bb865d1b1119a63348d968ccf199c6d242a79a8e0a9a181cd4506050bee6a182fa8cd734fc177433b8efa0cec3358d3d0d263532335c66b1ab51df6693877b9a261d5e67e875399ce1d4666c874d9986197e657832985f23272180cc4305ad0be6331865f06520c046318c4105f1197e32f8c8e8cc730ac2d9cc0718350aae5cd82aa86af2e6415542f786ae0bdc3318f0885ef0bdc788435786ae16cc3318f068b670bdc78745178a2e3b242d98ebe8a2f145c769466d8cda3b1c2d98ebc8cdb145c76846618cc23b142d98eba8cc3145c76746538ca6199473346538a0639ca1a9c3530cca39921a9c5031ce10d0e1a186651cc10d0e2818e6c86830d041a1865d1b210d0e3348d9e8683199c6d6433186620d0432e8d8e868319a46ce43318cce36aa196c32d066219746c643318cd2366a196c6671b510c16182832d0cba362a196c6691b310c163338da6854f0a9c18286931aa90c163358d6286070d4c18186931aa50c0e3358d6085f70d0c17d86931aa10bee3358d5e85df0d0417786931a9d0bbe3358d5c85b30b6419882a518ce0c1216cc65f19250b5e16b832d06060bec63242d78cbe3242155c2ef0ca6198416c82ab05ae19b230ace531ca21854728846b1ca5185649d8a908357097c30a41a9835206ac05786048bdf17bc544474b90e616ec5474389952617541c44747952617641c4468f9c5a38bc320868e8107088404480828d0f2a2c40d86868d0b17543424745937e159c547464b8002192a0a0c239029605023a1c221018a029404146138d0e2a2a25bc4b7152515de4f789f30aee13b228cc2390a31162e1108612897f13dc2c542bb80020b1415d4009801212fa157c2af150d0ed654983b5075d0f4611c83d0884708e421147418d461e44156473d88222b14205473b92522c84497459d81be04e4265459b95261674584859a8a0f141c08944db92ea136a39cc7f31515030e11e80c28e6f167454945978b2e2a4a2cfc59f1525001e003882c8e6b1cdc54343d987b22a42308c0011071092e125861081eb03d454247338fea2a2a398c7f115151cbe4688a908e5b2334548472b80020aea394c8cf15211c8e12089588e3f08e40a043d787ae2a421edc3db15210f761ee8a9087c30f8454844a78482129a38dc221010503be0778a8481f303e454240f181e22a12079c0f3150903de07b8a848613084c01b4005800a0c222bcc2450af1))) (q (ReplayFast.packedGroup 6 0x2a2c05a868113ee065c03a8a870e12276c113880913f2186a4fbc681029a1c7a4edca8b0f262004374481793de1272363c8710bbb21bc24f449d90d2127205ac0b500ee01cc4ed40b595161a9411c86a304121a8435389d9144e065c03a8a870e1227e45158a85082a106420b8a110f2602d41148a8901fe097421589fd10ca1774542820b078600d401786c68bbb1774432881705e627da515c7db0dfa20241134a27829a1c7a50dc28f044d27f61c9846900820d224fcc38b13f914ae4f98a8b0bea17ec2bf85890b26145429a8a8713f21c7c20c852b030a02d450c87330d4e1a8454289ab14360a545444a1b9516043c37786fd1012051450d87d68a5714ac07f4a1b805210aa50cc38b13fb27f454440b58f262a24219825b016a08aa50ac80901de010454249f980e6285429a8a87140210ac54588010f262a1429589f8942b08a411380b90a5603fa506c0410415281e43286109403056c54449fd8156093a4fdc6a713c603e24fcc0ff02621ba454586a70d4203fc4fc80290fae02e405a8a8904061764055825493f3043c1c587da93ef2a3c1548ab906dd27ce04a8a8493cf25745298a1e93c7046c54249df93262a220aec15d032e1c7a4edc6810e3d2766352847893af26d401586350415126e529849b143d26d608c80a1022126c6078806701e52136295884c935f32fc66081eb03e6082a4d6c491037702ac2034099837202640dd49ab823a047c54e49a78276082a4d2c81b106d268e74787cb0fa6128474a8ea30cca1e5426f88fa8f8b13d416684c4842f085c10a84c68603048418046c18b621b021ebca910f8a0f5a4a9ca91012a254c2e087c596060f62363c507121a10de2358495086e24ba23dc6a108f508fe11f820c89471b1c25146158c2a1f121a1ce750c2a0d0a330c6c70cc1140e30a85028f3b24043ce466790f6199a177c90110f60aac1778dd0865b21ec196475192020aac3a88d2e866321ec19847ad90f61eb216cc90105b10a9648082a485f30aac48082f885472404151477b92020aac3bd474d92020aac3a64305855621ec48083048cd30aac480866893370aac48087511a51197e48082ab0cbd0ca648082ab06510c0648082ab06010a4e48082ab05251b2e48082ab0d9634123d0c00b0f411f4e36387d28a2f1b1c28b466d8d8e19b2332c6c70cc91f2673a87c88f8f39d43e343538c2a0d4a329c6151c9e194a4ccce751cf1265e73a8e7a8bbb2a7442b852b099912362ee8553091a0a742ff84fa932b2a1408d803f01f1264e0b4871e9323081c15c82eb080d198e545866310361c1c104869909fd263e0dc8033037d1a2e3458a8a93172a1422f8030930f082c30682cd0991146e28d8547137922ce54882091166210430147e38aae34723f0c7e30fc208324c2c49512962a3c17684069303016c103497590361c1c3fd497381ee2ac407a48b58e5a2d0439448b3916622d41044969819204424b0ca870e6a2c943174805950e0114143880492bf2a1422f803d01e1256601e882492af0e2c12a4955884210a454e431986260c641034953952202542e083d687bf2a4422e83de92a32a242f0816b04a1253e40d875e92870aac48083290dca15624a0c37506ee2a7249fca8f04be097431c891b86be0b8c1b74917812a025c301491390d6243e49b8928921b2a140798abd01ed08be047825f045d179e542804508d2179a1abc5c106ad241e6f2837a91ef12843ca84df11f51e7e04a8a84801724043cf8907195a241447b800a920f0b64005490583ca3262480cc5f02ae3182363c6c7151d0aae1558a8491f73c0417b48f7854a0a8a424c849152105de27184e702ee215a478c5550a5123ae34f865b104d23a63728c9a91cb0bb446fc55509c523760aa81b8906b227441a820a91a712544a5841091a30b9420b873c824330fc0908c3c919f117422a469b8d361a7c10442f1950e1d9437982f0919b016c46448cb92c6287a464c03b0611224e4e68892893b275424e4861858e231a366c209033e1b3443048c785d21caa460c0b104150e061c0820a8d83175c2d042af950e1d8436082af162e1cd245fc52b153922f63b0820c915f20f43084357812a223a149cc1905250aae1ab8049055522866f2889f9b72373a018c0f5006203c244eca910122106c1ef41e5997e0794660489b9c5a10b471748998bc20bb42038b0b0825218614b8860912f139c57c84ea912b3a0c748489393aa151c4448a86912332fc3bb8cc0911f0554113488d8b621682445c1130c6a0f0a2e8ce2d0ba238ba444c1550999221e4ea89ba839715440e58602910b0bac271488386460c74103487f813e030a43eccbf0ede330243dcd7305a635d242bc4f310ad04d60d6875c825f30fc61e812f026a082a431c6b50411218610486b70d69217e7128e38810b021438d413f827e2a72178c2f110b32c8c31742df85be082a42bc4f1153921464ea86f313de26f233fcced1a05193e4ea89bc8a27193c12641db9522076c1f6867f0a2521261f6820d10921cba427c5b50b3121362a6852882c3058454e4783950e000c0f987828d932a242f0816b0d91033606680cf040d211629d8045068d20ee1298adb04a920e6104882d049920de40086ef0ff520d654882cf082e0f82419c7a90df2209c24f48318e1213fa399c4ff165e1cca417ca870a76) (q (ReplayFast.packedGroup 6 0x243a39eca890bc2185a369c28f08f711ec54546a79a1e1f84688467786962bc41a446298a6604f2302ca0d0a6503be01a804b01dd148e0f681f11539147606280c7040d126e2338a9c88f311ac4964433932e3a1a205ca87032e28ea145c56f125221ac24f428195e20f720efc169112d02d654280b483ab1a94351820882c32a4416781aa821b025404b87dc8217042c565810c82bf11ac49b83dc81772a2c3528604816b053405d80b5142216242c9868113f21f6205dc0b51422283c11c8a8b0afe16242c980bb00ee065c28a851d150e1c240b086a30dd2276c3998a1b0716025c0af824e82c328445078a031516082420287eb03aa13ac32687c509ee0f0c0b0860d13f22a2c35387db0dfa286c04b8a4c82c327e439940bb8b2602ea0afc0ad0ced02ee38f8680816b16442c480b5151608e405d89d90d4a1a8c104857f02be2a3c2c9816110de18420b0c16100e601dc4ef416182c21554404416185e61cf20afc6a504721a8c1048a8505a606ac423814d14ad02ee05d8a8482bb103457b840a8177053405d815d0b26057c2bf85930936148c28e89db0b1a2a240b8415f950e065c4ef4145837e263c2b940bb82be180405d80b50bea17ec2bf85930b2205340ef89db0b1a0a040a2849b00ee1454291816115660d2c1af8a8e85032a2c11c84790356077c4ed89370ade127c4ef85150c52131c398884b122e286a0efca87032e277a0d5ca9107c22afc1ed41618e3e14541a7828103562a220a2ca8b0afe164c0ef8a0102c220040a287310c521c7a0aec57f0b260a2c0ae81608517180411c80bb08f21b9c496846b0a660b341058041027a2a3a0aec14502ba276c543416182c22a220efc79314b1057e11c8601017611e405a8a8b0bea17ec2bf85890b261644502828b146228b40a6858d14be077c24a86e7124e24b4439846b146614cc1668733099a0e2c0b780b3041601041a4849b02be0e4403b8a9d0865077e1458a31145a05342c68a5115160a2c169823908f2077c518814d012a286c37441df946205342c68a2314521ccc374881d1026278c544809702c2098412d81df0a46126a0efc6d3125a191454781df153e09144d58a9d1432129c2334a51950e065c29a82870e3e13344c7808114a1297e2c9857f0b2202d4502828b145a0534263851509352946092820a9433037c1c1820a8da7096c130846b126e0fc41228533153a1b4c1c88a0c927f0b3c105428b9522286455f83db127e28bc16789db05152866548809507b924fe5458a2b150e278c374428b950e065c29a814b090e1c7c043820b131e0a2c37440bb9516164c05d87930c0a24fc54340bb8afe164c5428a8902c205345448a8f06be02ea302c18d03121814545493f832e052438f86808e0b11ac4944171892a24fa05dca8f061e264c28e82ed0c1502d63008a8b0afe16242c980b5017605c450c8793140a127c5448a8515162a444568913029a1c145288515132529465488a8f061e05841af814d115a28541058041069604f4169846b122e286c4c9861b00ee27e250cca850b26286424d8a8b0176164c2c48a510e6601dc4fc4a5d80aa141a52cc161151129465438197008a14ec3f94a19817616242c98a5115161ccc0398a1894a305245434097812e2a1251dca870a760762519ca87032e2a14022853b0fe5283641280410da5188e02a820a8c0b200437c873089671e4c5188a1e82e302ec30080b5152215fc2c9817110de211c0c681910fd622b44948611150a12cc0cb85230a3a2a1c4ed82f3151e182c544816106bd12ce302893708d62a3c18784b28c0b264c54444b3897a130c0a3835f069d126e4c98a8883b301140dc41718176180405a8a91115a15fc302817103b224a42358937150a14cc0a684cd0c1a13dc020813d151d05c643780bb0c0202d454888ad0afe164c494861108d624dc542853302e214cc039827d099a0424043820b008204f45474171951e0c3c50a862309362a3c18784b30e3e065c28e8a8713b6163417980b302e1126e2668147093518160a68a568937283409e417186be182a09ec30f0c0902ee05d8169151102ee2bf80b5152222b454586a504721a8c1048a51080a16442c985890d4e1a84542849b151e17d42fd80bb108e2a240b080ab147623f442d8a3281772a140a6858d0e3e1454266813b0166082c1e18055016604ec1058171150a01041af890d00f604f405d4a5785a609f20b0c14504ba163205dc0bb02c1126e11c8a8b0f2628c424d8a890156295c127838b0fb62a1c0cb814b0e3d295e055815b151e28ee51d849101ae082c1e18a5580aa044a528c5890d0223945474a3394662454308416782ce138a526ca850c0611ac525c041121929260a68226948f02742734a3b935a2a22519ca91108e28b42a84a15821204dc34140b5816a14742c98a1502d22a2250ac14d0e3d27ce168862290bb216c308452b945e287a05ac52b13e617d42fd857f0b12164c05a852314662a1c51d842b15162174542846902362854377861b07162a240558169049d278e400814d1435217635389e310b9202642d880894832a2412b8ac304a528ee51d81450e3e02041144a3b95161e4c5008a190fb528ce340814b0e3d28ae0a48a27850e089a4fec469108927de0a684c690bb2a14020846901ed202642e84e28bbb249c3f385dc816b) (ReplayFast.packedGroup 6 0xd7c139894090d72a4449b85508de321ac3784b53812e0254396416785da059a5a5c70f0d690fbe0cc819707dd2d2654882d112a5242e166867115b2133a11fc427121608fa5a2ca87007e00b40db439d950a046c1ce41bb8bc206ea49fc93f08562d141054b4785da17844d64b458c1a00125a1ca8b0f261ba25a0c0ab16052cfe17d8d191a592c0e2038b03081103e6542890d01f211ac48b4b3d8296131a0a0c16902810bee4cb82fa8ccf265c3334303932e0c0a3d5c9970f550a9e4cb82a6847f08fc10547598e0e206c3ac4397872e0b743954b3b85da1a1404384e28b5716ac1254b37870e11ba1ceca85007e1f5a123c39d11622a4211dc24704761ae259ac41100ca101a21aca93115a10d2598ca9311721bfa537c96714dd2cbe10083b3014e020a596c15309ee133247dce0d1c4e1f0c30a87cb0fa6128447d84df0f2a19947518e9508662a6471c87df16571aac70c4b298b82089a593c5c5145e089a4bdc54712f6131a592c46b08be11a449488ad15211e0665f878119812c5e2ab8d1889af16b4125438189ae3a3a07ecddb1bba03f41c049e7945a279a422cb170e291ffe3ff8807153d1d9e235893710891d8e3b1876707e526963c989a480cf019c53e4b23811e03ea46fc8df0aaa2c8604384ec963b15542774b1984fa14cc5894b1584ba08b2589c09d099d086610c8a73811e29ca036c06d04a925ae4b585189623098412d8a9c961f027c08a4a4782c6291a55cca8904ba058c52042a9951e0dbc55c82a8961b1ff440986fc8f33271c4f489c28f2f1e5c3cc82088c13376c3048ddc96172a3c2b2805f06c92c06542811914f9126e238849a8fc321a43f04aff8ace14444df4afb8156122420349979a760a3c69c42a3932e0a8c5728cb485470a8c6664ae5997e33045728cac95ef37cc6f8839d11622a4257ac5c5145a0f722bdc5c50af61c2a4c9c1f713252bc604a8287044e2bbe5738224805300b401481c095db1174382445788aa118422b8a9c95d314cc16283468a2721ac2894ae190d2256c4f789cd1385213e549837d109d23360cc88cc8d3b2a1423480450d190a7e28e829e8d331a6434e820895bb258c24f8a1e95b7175c0b484e69503019c53d8a8101852b5e4e08b31137100ae244802a83cb326c3498a871992332c0f28cad0cb92b46548893b0e512b3e420819d0c212b3653a87619c6a38dc3558e190f1112664f784988d872a1c3b086c30e292b2e04a8226958f0e744568a90958b3a843364ac39172252c49342799a1e09e46884a67952616c453347a38f46341c67d4ac1926e22b4498499990e226ea3e4c011002e0ae41738485080d1f1e06587308067132c0df81b900661832329c6530f910cb632987c685f70bec19642d985b233324cbc2a3199d1f264cb87c88a07265c74443418a0638c47234331866221ec1a08dc28ee30cc46df468f866236f2281c50313310d4e72583528ba3107454885d10eea1dc434745678ace2a3a147c28f150929660c6818910e2296243fc02110fd0e7e18e839f10c1295e45684b28ebf06443af47f9952217043fc48eb908e295a378c6f111d5233606388cc957f27bc54782ed0ace138a2b1c8410ac52aee3c8867b0fdd203e4078a8a942f2a4c516895d142d0a7e006829e956f0e5c163864a916b22d4548464987520bac32447338e662a2a37ac0c10272139235dc78f0d761bd435a46938f3a1a4a559c39708252abe04f8110955b21c443782089557294c37b4aa990e20a5a553c5410a7a2a72552ca310dd92a8e3c986ea954328b45494a9b909628fc46a4a999c920d4a21cca9312f210e254bc549049503de542803d01ed2a5614b86fe94df1afc35a4a3d92da2a4a3afc18d114a216c53741af947a1c420d1c1af03461d7a538c48b08a9032e0658a848c2b18543e3405d94e201740aa8a86951b0ca432f855903ca32b2541c53b128219da08ac11115720452540c05900c608aa53eca85011e19ba53cce3514eb266472285028c43008400c861b071617bc04f8a88843301ac310405d94fa29c453c82190b0a15f42c78a8b0df6017453a8a8894ff100470c4a7d94f229c410c85850afa163c54586fb0c4120ee41d8a8894f315f42c78a7b0b1e15f40338a79011e2a1253dc06b00e208aa033c06700da08aa45ec765117929e653a8a8894ef016c1b64a75804200642f680a301851886545807100ca188202eca8b00da0174310c22b0c4229a2539c021003e00642f6887e825f008400f812f150929c6544857d0b1e008400c85ed0b1a2a1251cca390e2129be31888470c211e363c6834287f30fe470c4a6b916229aa536c0d514d70e645484a698c360e2c12a457190d615c2533ca930b322c1c39b4a658d4a1a8c2ae4a638e1e25c44dc4a6189ee058c44b4a5f91760824437892692e725cc5424a5993de067c4dc4a5190ae04b4099860c949b04dc1054a33844e01a41164a199a063462506c5c1012a08c2180ca8518320c02501c29710de184243fc3c310fd17b612e85ec940317ec2fa894093c7138c06c84ea8b172a1422e8a85019e162a2cdca930bae07ec2cd48bb916e22ec10449df874a0b0c18588c6917f00f41a342fd823a047c17e83c281db14c445f40e981d203b435483c28adf24dc45689130ade0822487c3990bb217ca404ca8f05522bdc1b447e1915a)))) (q (q (ReplayFast.packedGroup 6 0x150c2de84c698672a242ab8d18973b032c27f4b6b8ace258c38386dc89ab24dc434892889a701fc44b436b950e01145ce41b9952617541b54131826229420accd31060504fe5b58a9318662a2c5438567150a0a1c02281b9150e2a140228a9310e621bc4388683068e2a3c24f815906ea11c42b087f109a6055409f8b8d09aa2fa20dcc15503721c344dc897912ee07545928355151d30d6549887b0dd508fe216823e96d7159c5438c33176a2a2c3838b5110e617544378871151e2fdc61a8a8903f62a14143868306e617b42f8838b18722a240fd8b5916d530e627f80cb15722c0431c44d18c1a13425b5c15516d530de0f581b6986b0d6c3418a84986715145434c31853618c44df4c2f99922f021aac355068d2d464de8b5113710c6618c880c96bf0ae45af44d389a62e32613c463184d30361d98c0c985b028421684088a1f16d42874b5d87662d72615c54509a1309e1c38c25918e081a611cde51789308614c82c0983f032c3f0435586aa0d12382cbd50e0a0d1a60ec38d1621306e32e8558840307fc1008206982f018c038815c982b1254222892e982712541ad892d08d60d32608c4670699303e1b98004981b029c2034ad384522b4c1154c0b8ab233ba4bdc97b137930262ac87568db7021c12946619c5a38bc44d823e89bf198436d84de980f36ec6e7423f922208fa323c19f0c8d2e9e5d38252980b373c7108c039bca2f147064235846a08dc2034907920e2f12600c36d149a10225ffca8f05c20dcc1b64bfd9a5a0bea5fdc55919de340a4d3c411166a269a5fcc2e7080d08c62f6823097ef010c1bc834a91ef199447b4bf58a8e26fa5f9ca930f2e10d227cc96d09f12fc62de8a9c97df0b9c3954ab5966a0d7a26bc28909ad22864508bc4869b0d3c55a834c97db15145da4beb8a8e2ed25f4ca8901562a24588829504a12d2e2aa8a8e8d9f0e2c4fc8a8915ce02ac12846b78d6e1b3c5a54a8d951a081a5f3c00103a900de01e803697cb02ac0854be380c2043a413c1d512511966146847109ad144e32c8512894b1944252882697c31b6435d49f78b6227da55dc93710d224c2344c68915752f7e40d868b1672186a5eec46104952f6e4b68a5309652f662d387368f0f1e143c34bd7908221725eac45f068d2a8e54286830cde04e41e14a43952628c455148af90d2270a137cd0f04de3442217c6d9085d1c0e40e8702860b2a2c37d87930e610aae15583051c321aac3c646f794861bda38fc14d0e3d215642a88ae97a72a1c37989cf0d850ebe1d583ae97a32a2c37d8730979f256c4084bcd84722ab25e5c1fd0e612e3e6568b8e96cb03045b24bc98c6a17ba450cdc7151e36c41bd88a0971f19a45c74ac588662b125e3c89b04162e4671684271c5d279e45389e6971f1564474833a920f371c5478dbb1b9e241a562ce951d063a8c7488ac511ed050e0ad814296cb04dc2044af78ede1ddc10649938292264a2f2c5e50bae1bda1b5c3ab06d526864d986ea90f7055443d430980720c224cfc99f13422a7a546c3870c951e563ca84de932f2a4c2d185c90e6d24062d185a9153923ee2e28a3f098d21ee2e28a2d098d0d0e5c888fa86772e3c5b28a8c85572bdc5b28b8f132e0d0c43d82ab12020cec72149a39722268a4a1cb8f16ca250a3c3caf70f0d0bbe5c78b65132e0bba3a8cb65171e1d423d9caf70f65141657b850485f32d9417c477b96ca2e3c3bd474d96ca2e3c3a6430595ee2e3c5b28997060919a65b2866893372d945c7899a8cbf2d945c7865e85272d941494559971e1562365cb8f16ca1b2a3d0cb8f0f41002e5c7800b19c633da250cb910941137e5c884de978b2bdc6fd4bc3971e33825e0cb8f19bd2ef657b8dfc8067132c5de8032977f17142d886ea977b135441144d182aa16c42684309809e0c22575ca930b3e2bac2cc4bbb86ba141a5dcc1fd0dd12ede0a5871e976b05542d884c682470a540918aae82cb056c38f413f899604fc2638165099523de5c8851711ed2ece2ab8cf897631a044fc4baf95260dac0ff8386964f2eac5934bad939e1bec4dd41d98a8e273c0ec8a86975728b404a8a9097532a4c45687f084eb09d454e477d8efa0bea5d3c16d0ea92e965498a2f15452e8e57e8344974312544a58408973f2a1c0a58b9d8a8a06e25cdc13b0166082a526c06f009629325ccc35f1049123e24784fa972f212c435414382861c7a5cac54506892e4e54988ad15492ca60aa8b2897233ba42f18eea8d233424348499d82da178c4ce889684df09bc5444b8f99aa07f466b47e3951233ec68387e283fb07f45444b8d899e2b642654b8b8bda1ae25c4c04704152e1e2ec8b5a970b010c09e4b8388663a525c0ca930b6211bc266814d070d2dfe54985d9096d2df64fc861a96f70fc42a848bf88d222fa5bcc7070dbd2dbe2348b6e905706644154b778efe199a314c20b008218a25bac2d10b5e133a5b9c30f12822a742a6836e96e30b441a74b6f80820d42564c40f159210425b6c42b07320f8a135cd0f04d634425b5c5b104592da60aa8287045d2d262348b4886532d94614812106512d9e10488bb0c210c061808b659806032c6024b6399de340c58b4a078d1e374a45bc8b7140d222629a888890db219c436820896c305545784b5f840e2d76054840696b718041d5888c96b31e3c3c8820884e7) (q (ReplayFast.packedGroup 6 0x2f662488be4979b0de44044bc382a6163258fc79310022c7a5dec6ed16ae1baa557c119155d2c7e3988b1f0df90c0e68c830286330c641034a719c4236ec5384329950a30641944bb39bd21eca5d7ca930baa11ba5aec84b17692d2e5a88beb137925ee4bd89b894772a1c1438a3a863b0c745f7460981fa08f43044add951e371c1bd8c448eeb0fb43ba8672802b0c7400a48dd850e2372567cdb9180929c66e78c02860f16f45ee42f7860e0bda4c9c8691379218e3508ab09033028408940ad950e02b429a8bb485f733ec17d47fd9c6a0d4a3bfc0c914e11db63b88dd28ed7119c5884743840a1d0a2d5c2910b551d4641688628b5b16b45d94745832e264a056cb4b01591876062877e8b771a9435181d51032211c42e433781962c0217fc2ff066d13462ec8b5c871317545d7838886bb1dac3b68a9e86b701843ad434d85261972191cde9173502b654580ad0ace1c1c4348b50855b011422f80f0815b2a145438045015a117c5678a8e815b2a2c5438a85008a159c0198a8f0646158457c854f015a28b44b18acf0e0e2bfc3a2893b08ce2d4454489cb138a1f44439887110de1a0c3a88add06b60d741b98a45055a2ef450180cb168624b43fe83f2855b2a242eb8287162207ec55c85bb011e027c30e822a815b2a2c2b3870716a221cc2a78561150e2a141918033015a2a242eb81fb09a20d3415680c702d20e1c1fb44d183f60a1c2684bbd9512175c4d583c30a02058c2734bbb8b6a02541154bb38b4e26aa567c54506a92b362e38bd894df21040804a0386b62eea056c51f0159279e3c58acc8db72a2447b85ed0db6082a47bc13b05c210223bfc0a702251d3648b82268e5f015403d465b99ca33b43a98c328b37389c71c458f8b62166a056c0ad1516159c54388690e0e310a281cce50e9a2ddc5d9899a8723046408e811b0cb5040649b886b16361cba056ca8b0e0e2a1c54280ad151e117c022854506a902b65478a87150a0e44545850317da032c5c380c5018e2a242eb856716a221cc438886f18262d645ce838b015a05a461340ad815a0404127858f04063092056c10b015a309c3a08bcc8a072a1c5f68a87150a0c8c2a783911516159c019817305590d3654481fb0a062902156cb5110e221bc5ac88731512175c5428045050e07ec580850315720d7c520834d069605b449d854714de30c40ea867b055a24b446c877e8fa3252c350892c87232a2c38383908a0709cc6088b1087232a1c54481fb0ace310c4398a85050e134454742b183ce0ac2139cb110722279a138c27304e2250213fc021013e17ba13acd0f1a2209fc13a44d18a8a2fdc0aa85b11466134214fc5031d2a12ac75187d111ed00561db88c68027004c00a829e8f5b21940c98ace8f5706340c88a028d6f25c43c786b686631eac19842a7854e0cc2250c2a70f590c1e250830685ff128417f47b3977a1eca5e0cbbd1c252e6e5de8e1085b30b645e142a385462f0a181cd3306052dce6658bc08f2f2dcc54746cd8f2e1b32287c50f15252e1e5ef8a8a965f07ec5c349a58d42269243fc01f10fd0b562fb82d4806f031c01b4397818a2cba15fc2bf072d2bfe2a38afe8593055c1644ab5956a2a223bdc0711735199e3bd86668a17142c28683c2978b29d43c58e3496d726ac4b44a5d823629725b1c0a5040d2c5e02480611071267e04487428e57267c74f42db85b61caa52dc28f0e61266e4cd866684af093c03182568e07296c3814ad5871613fa3becd190ef92ad667d8b6293cf30742f64751893e279a17dc75105f52ac64a58aba938326ac3eb488f8b62223a436c5590ea51dfe49d84690c0d1dee3bd85570efd1e0e49b8869125d1d7e4a5869b12591cf6437875e8dc70a3c1e341bd837e2ac40de41e583ca2f0234ccde71789187e30f86fc8cc70a5442b465b823e150a2a4c6a31559150e480845088c30b94105444785da2ad2094cc3f025230f21c1c49118190c8e02284710a920d5216bc4cf15aa132216ac5430b521184148824a83a32a4c1d58596824f049c33341cd978e38d2021c043172905de58b8a8882831ed43db8728827f140c74a412798121dfa03ccdb1151e371c1bd878680672a1c2b3813f15122a2c4e08c35188e1b744b68033024e01e419181fd0ace1b744bb89790cc5049e543813f151630d45b58567188e1b7461c896d1382049c0198c35027e2a2c6238a890bc22a3c2b386dd12f225dc34c896d150e2dac0aa8a890aca2984331881b17be1ea424f861b10da196c14789bd0a362a143ac81cd05aa271c5c6822f03a21b8c27a81410415049e54485e1157202ac2448a8f01a20bb44d6873d02d20a54411889702ee1834093838300aa141c223847682830b5c3c14033986a159c09f8a8b188e1b744bb897912da2a1c4e08a89006607f40fb83230d321a2a019c13f15162a1c4e08a890bc20504624813f151630d462385670dba25e44bb8699150e2dac0aa8a890bc2198c40d87a90c3621b414789bd0a8e00ca624cab901a10c8e2f08a8f14c2034605584890bc22a3c17687c916be034402d83231802141a623c707151531166e78c22986b30d4543813f1526159c4348c42986b1c1c54549c18ace21a426a86a30d4a27043838c4293832a4c14b86dd13821fb42a38c3498872d444de8547176931062a389bc987707543f04c3982aa) (ReplayFast.packedGroup 6 0x55c04080b904be09841c9820b0786275c0878481009e03b410382c7098d0e4e4568a91059e3172087c6fd0f8e0e2c087438f809a15ca139c25d04be09cc1c7839304150c265478ab90537082c1af82e30551004e63a8a850536004c2bf8593016a023c515429b85360e5c415429b950a31d414d8a85006e2a3a14dc397040d074e29d801900362e120d5ca8b0e0e1a1a06bcbdd035604dc06b82a88153105c17088d28027004c54740a7812225ca009c01315222a1463a85910b12164c2488c87010e003c63d830905da104a009c0a900262a2c45c8bda8027004c2aa8685024a2cec1768a31015222e454282d315161e4c2c885890b2617d42fd849105fa029c050841311fa01ac20d8a8b0aa211ac022870712e6032c63c40a789220bb463a85910b122a2c30080b50416021c02a80a70c3a2614350874b124d02a65428c750b22162424882ed07062cd405a8086813702a40518c16810f0c7c61f4013951e004c04d8a91010e2a1204dc01308d62a3c2c8857f150a021c1f0841b016a2a14009846b151e31d42c8857f07b2022c18f88cd040d021e3b3830e80272a3c2c8857f0b12164c00988ad1172230c548849118de02d454281ab190e0c7c04340138fd61804496892915161e4c54280130d6226dc30940138536180454787eb0d2e23340098929125a31d428e8239145e12545478a8b0f2631d404d886911962ab44fe88ed03a50a6e54787eb0d2e2334545879318ea164438384ff15120e2c58780b518ca081a0e9c7411521026e2c8858918f60bb420340138c022a3c3f589290d2e2a142bf82d70a6a131c04e8b3d125a2a2c3c98c750b2216242c9801318ea2a3c4668c7a8027233428e82070442004c38d809b1522025c3588a3103a60a6c309409b810a1254545879300261c6c548809714621ca44d98a1f11ae18d46444085813602123f5ca8f18ea15fc5428c85119a322c1038c8d15162a145478c85119a31d46458207016a08e40ea86a30d4a1e4c3f58c8f0b2216243008847155a1eac4978c1505e6239c59a4c8f98ea16442bf8a91061206aa646c5351679322e54280cb0b22164c05380829913188c4454c85951e0c3a3f5ca2f0fd6287a63dc0a1014e321240cc119103127060a5827c8a5f029c38d43098b26321c20d8c84810f31d42c98a85190e20ac54587930afe16242fa85fb0836106405a851d040e084c01d83090856021c35186e918f60a3c29789c0810f2a145458793105a021c4fc87db0dfa0a3c3eb80990a5e26aa043c16d010e1afc16b4c87814e004a642c0b5040d320e43f826704da2a7235fc79304121fac35f875098ff31fc5454c818db215c263fc82d0d0d31d663a82c498fb204c40e867296f719cc5bd4c7b95161e4c37489db051e026263cc4ff14b60e2c54480a30d1a01a412a4c778db21d4263ac5910c962a3a5b6c1550c1d0b2e1658b6c98af315c5494c4d915a3134549469d851e200434e8a8698e717644d64c7195fa0d9a5aacb5513750f6e4f789be85032a4414083da849f05b41274c6f803e0064050842b081931b614781fd0e61030e20d80a10232030a1f1c2d107c531ae2f08412956b0c043ce8cb5185e2ad20ddc2eb037531a654988ad0dd50abe54386ef055d1dfe22e877e98cf273c4dd4c65840a267a631c097011622d24cdccfb13351cae3958e9c837b06f45434c618112289a62fcc29024219a2422c60d11111cd60fe86b8895b2a1c25686ef0e6a1ffc4224735950e1bbc2568734935f26bc3728a868c6f2a4c45c863696632a4c5298b3098bb2b1c20b81aa98b710ac0d548dd91ba2a1a51cca85012a0a1c34e465b98322a1461481210a050a7e747829e839324e451c41b383f62a22003c1b30392001a2acc1fd0e650d066d883010f3a32d4617865d0ab2196c5fe85031b720d024b0c65512c13166415853b0a513146628830e98af175c2374c558c1a0b8c2764c5180be3142629c15309ee1322628c4910569313e14686b888e716dc239453197863042183c5310bf20a341834a2782aa289a626c8b1115a3032625c7a70add31260a6858c988f01e43c444cb810e01f42654b139626131a060c36901820d92622c2f306c9310e24f86ea863b0ea418e4c3d86e630f256ec5050f7114de2fa8536958b125424580d484e30dcc1bc8270909f0804427434195ba01e470687891c4238d41a98341158930fe466820684ef2004362871484e309dc1384c3d85c20dba51ac8a3146a23e45cb45d38ba6125c27d47178eca1c5a39ac7ff0e6915d647c857498730b8c105452d928214b41a7443595261e4c21a4bcf955a2f3a247c5df091d30d65498793186728c45de4c118bda3044105429985322a22099c25d0265262e2f68211131504ce12f8628825b04b4099820a8aeb23d41f686550ae92a965498793154930c654e8b11050608aa613c38b0229305e05a831e867f305c105426584ca250219ec94b0d421b9a19ac333066a243213dc33d067e243213bc27b04ee082a612c93710d224ba59dc5d51675307602f829917b1304e08f84a68aeb15d43174c11811e2a02606c1fb0bb211ba602c3e507ce0d925f5c28f01e128664008b590e61037e05f80df0c1519666768a1917f914de29b8658966f176459b4bdf82a6163405984cc82cf17540b34b0f82322c3a5e1c25d17852f7605f80df0551))) (q (q (ReplayFast.packedGroup 6 0xd5a23cc2ed0fa904c6098847883bf0c040ef433b92860cec5434a1985da2302507ca850a3a2c024fdcb2d15e6314a4facad105a60d1a4f6c557151127863d682f318e62a3a4ebc0130be50b6616c8cbf05460a9464d8c9915c633024dbc54713c1262e5bd8a908137026c547452d861e14b22bac575150d062e0c58c76842b08544c5431985720c622ddc8a30b751b060fd86c0819b0334542465f8cbe2ad24cfca8902c6290405988968517197c145498f966e2a4a1c4c389152526164518ab08127024c548406580420192481cc3d151d23fe58f8a8a91db303454945ab959a2a4a236c46d0b550ab61568a848e0727d438148a5914a2f5a385c8a717b5165e5cb8a9089c32a4c27085968e032a4c3858b4f0dd5184e3098a8a8a57287454944e3874e14aa1e8c30b09c5031638083d0810b031404240c38122030a325c3b10c95239e51a8a9091bf125462248cd83f2267a192c3251199163e2c78a928d1322a434447ad831a1eb23d5c8c30f550b7e16f8e2c91af2aac54948d3803a00644d748d18046007c4d748c18bc21022443c0450fe500264a689ed0011012602480f08de30b4c019410182022a420dfc4cd0de206fa442c2e509cd19f633e86ec90c72c34545480993aa1bcc4de47f9951e0c323f5c36f005e0d92015c0ab00551f664b18ba48f8f2bfc1a446978d2e2a423cfca8b0df628623b3c0c915091d4650c8a8a86a71d841a94447951e111c176836e8e97159c4df41df971e077a399cc4315251c6e5de8a9280632a14018853083832a2c40080cb168500d601a81c089d317041638b6c80d313b456f84e880b301a402c825085af0b3c16b470982aa17045778b2885bf38bc44d82de8de3263c46046b195220b443fc469785860f62098c321151d04ae528813102561832342c857090d092e2fc824a8cef14ec33b463d9146218a30ec1fb162208b2309c61b167213fa1eecb551379024e049841b07b918460fe87930c322a222f3c9cf150e011215dc2eb0575164e06585e68ae72a3c2b2805f18e22c2a066c0cd12be081a2b7c9631759158e5168c688a57022c3a145158a662dc2271c2e9057511e654784850569114637d888688471af421143db802e00441c385d9080d0b6e4e6863a857b30bc37281e484331c2454541df995a2a1c64c86e5183503b659084e281af1bec54340b991fe240c54f40b58bae077a050c95b07b5010e1bc80428073047c2408110802715fc2c98a8b01421e4c5448a850026003c00b80b50172035a009ca8f0b2616242bf8a8b01421e4c0098a870dde2a2401c80cb0432164428e899f063e0af403e805506f220242aa8a8e81af18f4539409b957203b201cca8f0aaa2a3c2c98a8b01421644544899f0f4e00e40ea8001040e149c01b4039951e164c54580a10f261644544899f063e1e9c3d48013150e1bbc2bf85890c02086406b8a8b01422a243d48a11151e180402a803918961244548809b14b900e62c88593151602843c98a89133e0b6c547831f00262a1c377857f0b1200e4369856306f2202201cca8b01421e4c0098a870b261644377857f0b1200e4147862108a100e60508a8f0b262a2c3c985911512267c18f80390afe1624300856f15122a3c01b803d0a2a14ac2b180190036297409e849508f115be10382bd0ac6006422840d780fa035c2b782db951e0c7c5ee852b05b6145401b82068ac72a2403e801f182114ae5478bdd06e61a0a28cc9ef12da1272221ca8f0aaa0ba41b242bd85b60af209bcc550415028654784911516004c54386ef0b2215fc2c4859308860cf437e828f026e028453d82ed082504de5458013150e1bbc22186fd051e0cf45ce8a85072e1a1c54785910afe16242c980b5063e146409b852b003614c4544452b951e12441058055056914661478a89092202ac52e841305c214c2232c2ed11bd11461cb8a8f09222a240558a5d00fa0b8409b841280fb2a242f6820b0b1a01f45204137951e0c7c24882e1021204dc53b8a8c88872a2c0098a870dde2a141cb8a8f09221a1c2c885890b260e2c54480ab17ca095402a805b04be097410580b505c22a34084841287c30c5455143d18f4e0f421c9c20b059a114219eca8b0f261f6a184ca850082046c079428b956a2ff20afc28f1545043e04a8a8481ff38dc53a40ef8f2614aa076c30f0aaa18e400e830881532a2c3c987db0716095204dc6010b1216445478a8b0d4200e4373833d015212540098a87151215fc2c985f50bf61bbc4ed86f108f61a1c542849f051e1e7c1458bbb10ca11ac0af825b0bda158c07f80ef0c2215341798b030136182a032c01900ca17ba05cca890b2216242c9899f040e02d4039825f148100e60098a870b2215fc2c48593151617d42fd88ad141e22e446188c514262a4437c8a85190e02e408788010f3e286c5dd815700722004548879f1436055c64389f902da01cc3a88213040e0b1c3258a8e80731ccc5ce87d913b21d4411c8c7702da2a2446885ed006227ec2328039162203b4103410f8172284c46188c51516004c54386f9150a22b45488a0f0afe16242c986fd0e6227e44ec816d08861ad40ab8aca81db152c44240b98b2622e44568a911516004c5438a131186231437c8a8518fe321c50785910afe16242fd828f0dfa1cc43e3838b13f22764544816d047202ac35a851904aa) (ReplayFast.packedGroup 6 0x282c2f18065151e124404d40f9850e2a240fd8a09141627fc02280830df205545e184db019609f416982cd078603e226dc04f0d461a9445f408394a60e5c0278a890156178c041853b03aa1a8c000882b151e157c44389ef179d020e5298542809f08e40c9818f14a62a245058b5701961c3c2978a8701062b340658a8914a61a842978a8716ae282c2f1870f047202ac009804f1512020c11c831f151d013e56d85810b2a0e1c26d8bc30db21ad417a825f151e124402d804f02260b846004adb9512178c3934acd951e0f6c103818b156a016c3928b290df9013e10583c3009e141a393c1fb1119020e05582050766020a297c52f0bc6294c11c8a8901561c9c0658a89015608141d980828e4f157c547452f81961a8438782390326063c5448a0b16ae2a3c60e849114ba062c4b88ab50db227bc0ab872710e631742a3852f151e124402d803b16522ffc40c86fd0eba082c1478c368a5f2c841c380890a5d157e192855e876b22b41da49b393662b3250eca910732316a048ca850a3a0f0c04880f68c6717543194a0d82a617b45064a1b9c0a2a443c58a1a921f2874542459f8026243a1bfca93075618042cf404b951e0dfc1b7402f805e012c2834a6b94d629365638a928f0b2a4c2d881fb18ad159600b800f0ac919762da85a08a87032c35087070a862a243508a8f0196124452e839701561a8c35281fb0bb222fc5328971047221cc32e805b10322ffc55c820a8a872a24547849114ba0f6c1cb80ab03f617641768ab91432150c02d820702d22e9c56d454381562a3c2488a1905da29742ec810b0a0e20646008295053a047c1e18a4d10e604241b385670a9e2d444de85470a85168623780130b4101965428a89066e29cc032828f07161bbc37e46998d32371c3c24c6583f62a2262ec1fb15112a5e2388291152d1ac624b856109f516fe54884690d61157e248865c88b707f41c5864285132a4c2d88bae811b2a44046855e849716fc144845b04951866143861897272a4c21a8b57172531560b184f709cd0ace2b380610565314e59d891a9897032c27f482792f225dc4d9882684c7098c54449099c5a24247174aa59526229c5524c459b8e2a3c3d8837a9107220c3f54c438b6223b230bca890bae185a61fc14f15c50ace5478485056530f60448618982b046c591c03f01f5191654886450e520b4c43d47ef8f521fba354c11916450c5e022853b08be0c5c3544033882e04240198a90848f091c4568c151591306e2ad879697772eec54542cb803a0b2a60bccad0dca2eb22a9c7e302b112e625c84c117a9152e2a585531539077e0ef8756982b105c54840639512028c03182548ee71dcc3ae4c0d8e0e27bc4e149a7934e13b25fcc3db10152fd63838ae0817302e47164bf38a8a1bec5434bef85c613d40344bdb91722b1c5a34bd78b621cda3d7c7af1b8e374a3bfc8830efd1976103838717f10f6e24880ab05ce0f6a2fec3010cb917de2fb85fd15392bee1d58afa977b27bc3838bf497771c1c343417782ee2ff2208c2f307062a3a05fc0bf021210425d6ccb5185d22fe556855d12e10ebe30083ae86370c6c45f4a519522154449d8a50974f1dec1294ba591620eac39d4b678042008c00e85af05ad20ee41d8ba690a725b45bc41d1952618040e8447383022c442394251871609422b2ca930c02202c1d741678aca059a280c30f0a0120fe429883f16cd2e8e6838d1c973b18c4633469790d20b6a206c9cd0d2d018e031807108192e5e547836d06ce159c5bd4779997e33043b98779153d0a0654883990b6a0a025c7c48512052e262348a9108d622b449643d98b8a2eac1ec4b85939e12ea457c9cd115d2dee439830f16a11a5e2f385470d2d2dc64f78bce8d2f2e8c5b64385870a1a5a5b6c5470bce0d1a5afc9e9138a26fa598ca930f4e2cc258aca930f5218da495c92b169a24a2353c869139a0f7205cc0b91c5d1a560a98b148af7178c2bd436b950e05541b5426b84d61a543534a25944a291437649718e0e1fde4f789b88df317142d8871a87af27541eb45018a6623c227ec5470a6626fa217c469008a1fda18ec2c7063900d63c78971085d00a60148477009a00d20b2c5b11491051e0a3816485fb0bf427e850113551b1636286f889d7058c2754b5d861e2a3a50bc8ad142d2d5654581fd0e0e1a1a5a7c2c516d926462f089909693152c2788068967b032406589269673053400b82010b6228ca59bcb4915212cd61cc842b08252ca640d838b05822a22590c207070e2c7e1628bee910f221c5434b0d8042008c547830f06be0b8c2aa82a89617215c2664adf8b8a17042d88a91115a1c6a452c96f11490f5e4348ade81d702c45c440e381d6038c1eb4ae383f6163256fc6fb07b92b36437887117e52b2e3798ab592da27bc4df450b8a1626aa408c631102115ae2b5800305bd2ac64518782814f11740534aab862e3162551cbb7040d183e163860e94f714ec02286a894ef2a4c2d78c5694a31cb404b80f0946b175c530491b9236082a15bc9ef056d28ae2a3853307b92876064890c81272a441ca80929437107471a435783fa1e4c1ab471385da124420942d78416183416b46f9950e1be4389494385a62d723eac5e116bd1dfe1d0877e8e730a3c39c41b9952618040dc44bf8a6a12fa053ca850786029c1054357850e)) (q (ReplayFast.packedGroup 6 0x155423c80a30c0a06ac2488a1900de22345498ed500e2343c656800b1852125c3d786f90f46108403589ad14d63864720839b1c0604bc44d801911f223945f78c5509563a3c5428c1918be1cd43488159066207045428a8b0bc20bb42aa8479014618140d58491143201bc4468a9300e201ac4d68a6b11ca090c29a8a8b0e0e2a4c0658c1f0a3a0c3c2a882c50716011443d82550e0a07f44d04243936a25cc121893b16d2209c21a41c1950e326426d86e5167e1d5c28287b90cc62c3c0658c1f038215446d885031b72116c33587530fe21e7473f8e250c2a38e43e583408cc70e2c1218663067a313a39acc0b11d21a4a2a8c4ff0aa2184c39a4a0b8922016c28380c715092236446805b0a0e031c54241ab8bc22854505806b00e206aa505c605115a028c2f082ed1742282a50aca9315161c1c40d86a10c261e1402e847c83572a2c0d58b550e0e11ec3c9828f0d710e6e2f082ed18aa2adc051855508f20064215855505da12441cd4a0b951606ac315c6a10bb9181605180190aaa11e42f082ed18aa2a4455b842b09220e6e209839b0c5509ce302827294132a4c0fd8a6693ff16dc5f84951952206743034301951202ac3648ae712a1088e0fe838b09fd08761808c2f16e62b942fe40f1843a088c07843439c062a4474783428b07160c1c949e5859a2fb24abc957107527860278b4293930d7c4e1c041104926de5bb89af1811260e6178905052524d649a893093032a3c1868b8e923f1704578491b95220e5441a48f98aaa01a2475c2b5117d22ce549839910ba2a223aac05f0ea90e0e2ea82ed07051dd647c835d0ee9185e10186168cbb0e642ea82010cb914be54389dd0a5d143e54985d50a1d229617684910c5509de13b8a86911b0e1c5a34867852623a461748658df21f8a315ca8f063e18ac1034267852a099c04f825490bb175c0fd865c90b717f46044651870e0a22297c6510a5d20fe67c8c088fb30b3460744c9899a2bcc26447bf9a060c0a3c1c8ad0f05198e14e86628f771c1c27f47b3915a2a4c2d88c4c85270a4c6178b7315ca0d323d7c497196a2dcc60b8c9b06991eae3498c0b0dca326a294c7a10a5107665a8852703b2270a17cc49705f11e766f58b9a8f0337ac5e047719bd61eca3b0cde917811d5e3b887ae8ea71dc46ea468f8d1e1eba39cc68f1ba91c9e68d8bfc85b30b64678471985b233ca005c2d900150a8e1518cf08df30a8c679433b86761d4a36ac33b0ead1a4e19d8cee86030c0434946cb86021e72149c2930d2511ce41f820882f305e4239465f92362a3a17dc4631641064e32f82fa8317064c0c542479172091a2cfc59f16fd0ebe1d78a928823216c20846c597ae2a4a35ac9cd16d9158e2b18a9287b328b41ec45f386162c7a0c3c45f171106164b18b8482ff285c549417b830a061c0bf817b17d116ce3ec8a9284a7094c5454553801e2ce22a8c0cb0e71101643388a483cb306415e8301080a079440086ef08f51016180879d0546349420242bd9a4a0c043ce82a307c20af420244db995a2a1c64c86e5185204843654405880a136a297ca8710021b12135ccb504d630ba294c7a30a51136e15384db02b114a62a982a689f721a44dd44db99e61f8a250ca8919f6155c3d2449785261e7220bcd250942105c15183010f3909be5448cfb0aae2e8a134c16b04d109ae13788d30f0209aa224c2cd0d05105e67d8a890016155c3d24405801633cc3d143e19852048417c4305878603ea164c5c50b6214aa15ac96d14b109f655689c284a72004182421f859a2d941a5421b8a6a20ac29441e98d460754556885c83c707ec5e141cf83fa1e4c24f8a89000216c42f6853117862b8c074814d1302141a0d0c4970ab613ea0b0c14f04160f0c591414593921b5207cc3f107e624ba059c0b30b1902a6548841702c1026e3c58760809f013c547406590562a8a027c6a11512032c04d8a8500ca03e454280cb1512026c03286a50d461014009804f14ae02a40658a8901362a140328a890bb20b8418780130e4e0ec41cb85d909220ad427a8b1d02d22602054ca8903f6124452e85d90b621c9c054807c81f32a441cc8a890bb207ec4eb406592da25c40d0887316f227bc38389bf009e032c35188bf10de247c3d3818b0db2287c03281e913061c640f181cf136e2a1c4f2842f0b662a4452b82c88153124454485d904be208c40c858d00b601cc1c3404f809e2a1204dc05f1841020e1708109081101963ae875b00c22ca2027c04f0d461a9445f8a8903f6178c009888d0a6e1a8454480cb00ca07ec0558a0b0bc6026c0418a87151e20042488a5d0e0e0c3c37e80a90716096c13085ed00720b8460d89028137294c1cc8a910b02051404d80cb0d421a94351804f03aa019454481fb14a602ac50489ff16ae178c43280f907321604548893710821eb449788b30aa22a3c17984950f761efc6168a5d0e0e102436d823f0892020c44441458d422a2402780cb03aa0e5c03281fb1416178c10d853300022a2405580cb05e60514547421b8f5614cc16988eb171a2c4c4fb821b043e0f820a2c49114ba1c1c1878409142a17bc2f6838b04a602a437e8a87051e20ac0aa8337028903e6009804f03aa2a240fd8b5714a6178c4f085f31521026e35286a31512013c59788be80cb2a2407c8a870d4a013c35188bf03f6) (ReplayFast.packedGroup 6 0xd124c1ce21091a300a17cc293120a0be24b2c4ab08651f367418964886710cc3e6496588663a5a3e0ce271c751e9671287c08f47389471d47a18f421e92005c00b0f4525863d087a28fa73b543e947959daa1e52493ced70fa5145e76b8516909f3b5c3ca41dd924e0774494409180220242036c81b00d9208e00d8a0c8eeb213c549417d91ea1dd20bcc17d02f114be4118a90891f156c24741318d4204c20c7c1890a5d062e0c7818a88db17d423646418c822a2a133c2671511185e30b8a8886771a4c19d424b8a72092a3b0c761151d1a4e10e86928f0f30a464c829318321e1a4aac867150d24d614381551007023c118462f8ed218ba0d7c80313a206ba118c1fb0b6208c2163c2c710150be617c8c2e9213251449a41118a0a1ef2073c0e70221241e35080cb161d22ee0fd8ab883d31a9445d81e88b7715242dd431b85a20c6a475cab7010d23961ca87f9119d167e2408c1288db14e423643019016167a14cc29906010996132835e915321bc5ac47d585da1f52320c7070bc9174624a848501a916e64b285b8814f008400f8019150a0324053435d8c8224241ae85d086270c4c472441b8b6222a41c9415d8146106c0ae48e5808a15141628bd4917b16c44fd48a98b622cb2131cd1104c6343a452c019003603f2450c741155922361cc842b02b921b640189cb0391219e022846905a210bc57e8b94904f258c27048238cf622a445a41ab833a06aa3f8c86d0cc51fb634c8e0c8fbf32d44c147c38f262a4a335ccfb0cd62a220e7c30d06f2073a247c5fb091d1efe61187808f731bec4ea89bc8f5f032c398479d939a18c44dd47878cc61a4c68147618eda1ae21f0cdb907c119ae605866a8eab302c436473999da1efa134c5e104d10f863a983e08ae72a3c17684910ae51cd60658bd080872fdc03d804284ff2a2400c827e8e27310c5494047805a011c28346f98a66151c5f989ba83c3159c2aa81e08deb18345c64127951233ec2ab81268d93278454546c38b6214c235cc32306f519662ab86588d0f1b946058d25151233ec335cd030cc7155c59f409b813629d2178c65505e1197e45181da8aa31544544462d950e277436188bd12c208321a0c94106810036008800f001a10f2315c6ab1c323882302c5071511179654586a1170d09561c582548b9710ac1ca84128b8f008400f8019051e20046088a84887b2a3c2aa88a483c31c1c4dc407b90e611ac21e892880af078402b807a8b4336e439c457980c21d522a8ca85024230646148d25150e1b9464c866719f5103e2048b07081d01b61c5806d0229090e544835f048625022a1c39913ae12da281c0970cdd0abe5438801055d13966dd866a89b714d45da409b8136286a250c5c70b4e1682246c37b151d03f607e8a8e8737082c1af81ce868713dc272429f843a305c64d41cd8f5207343528296839b1e9c2a481cc839f117c4e141cd951e0dec6e387ed1372159c2468e03039e34943c98ce50f421284544855719f61e9c0fe84db195a25c416c826f02b20cc46228505039a2a3c1768a890bc207f4242830d0a06007c41181690d4203420e6ce410d4227646148a8508ae150c6768ed51a062cfc3b68323039a11446338db11cfe0d0a0e6ca870f26164c7018a890aae349467d8ce519361a84614829319da340c59f8a850242306436a8b771c82386471287c30a863b544838e0d0fbe388454c8653039a2a1c2c98a910f521e9c7558a05145a3b5473f843311d60e6a0e6ca850f521a9414b86a101962a243d381fd1c823aac4758a8f053e12442f28a7514ba2ae40e645038fd6197c30684e582c6139226dc1fd0d91123654781cf151211ee17685e109222d0222dc0ab0e250d0e2558cfb1d560d0c6118dcf1b722cfc6818ced0d92115e65687ae87c31e746e38dce85bf122c52e41cf8d422a145448a8f039e307465641cf950a30643508c5f0f521e9c47587ed0d4a0a5c5478aad1372159c0ea8001150a1a840658a8903fa0bb424885e114ba073c3fc83ad055218b410381690dea17b452041cf8f261ea43d388eb0d4207f454485e11572032c3f686a5052e2a3c542849114ba0b7c6928ce51852125c151826f02b2371c2ab8cfb18320f844338ced1a062cfc3b687a109420cc46228aad1376151c4dc85671d56390422d845118ce1b946d888a11cfe30241bd84ab16ee2ecc3b087870f7a383c30a8e271c722a6421989a31daa0e5c22b8bef039d116e3c987a90f4e23ac35081fd1512178455c80cb0fda1a9414b8a8f150a124452e8aad1372159c5438b69026d115e1cb844988f2118a1cdc4ab13450d2e3508ac2868315342bc431f8a660702160c05b05810aee1b9844884db119c291424381461734136825483830dcc166834a835715c442a8208825f0c3c24882ed11f204bc30685550fd504c606589b5150904be2f08a8b0e0e04c40358071025e285423d8687051e07f43c986b8825f04bc0d580c9150906ae097848d026201bc24287f90146155417685cb08f22d24091811312aa016c2fc82b908ae2a12098c12f0146121417685e10826112c2aa8479057214040128130825f06ac5428605025e228c2aa8479038204645058a7307d62334103831f057507065458707129618ac34341ab950a17842aa84791526285408c8a0b070e1e12097c5e104d22a2c3838d2505da))))) (q (q (q (ReplayFast.packedGroup 6 0x23e62aa830f0a660b44502894285fb0bf447c415d88d20e640ae8b6493b30c244d8829a9393175c53089c9168124ce0b18a4709ce02c40db48c787620b1446344d382a213dc26981b681e30c240788582913738644a98159140e0c8c28285c90c2a2a643bc47a382da2afa2e4ce1910be1e8c44d8b911c4226bc2e447799d1e12ac4ec466b995a30a422b895302b21aac7208a070646044430a89d9153223bc2cd892f1806306449c8933113e317c3bc866a91f3225c47c8163187100e605580388093025c02446178c2e081a4bac6a50d462994591469f808a151415d82cd14351a26350897512961a243c7869f14bd2db640b8a6509a926864d0839296cb16bc4f94b5793aa11d232fcc030cbd2d566568a8719321b942fe866a96932a443558e031c820d3c53c878b169201e2331c8730575197e7108a790cc50bc64ea82f10cbd2c562a382ba8f833a3c2558b548cc7388473f85050f82185458a434d99f62a241a68662946f39043d887610a0a217c51b465f8cbe2a425aace410222166c51b4b499522228c2cb88db15610a9e1538b488e5f046c3974b499c821d5c56e86150f961f4c17b884f0cca2e0c54c885f1b8e1d825a1ce410ea60c8c08886150f961f4c17b884f0cca2e0c54c859b1806371c6034b219cfe12ac511ce191c0639043b0889f0a0a288c51bc6151641288e70c8e031522217c3d18a230cc10cfe31a833e8e5f01041bc872e93072c3431c49438bc22d02404c8690aee2022428c6f313aa21445a189bc90b3380c1f0889f1c061e8c4c14765952222443bc8a3703b51c5e4a181008cab2a1c32a876510b21c5a5a1c5671683298409b47178e2e2a1a3fdca87031a09dc4008b590e7e1fea551c6a30d4a0a5a474cc2908ae32b462f8aa311d22fea38bc6550e2d197e49b865e9673155417682a891ab24dc33d88d494af206452b89b485e30bc4543434d88ae32b45438c990dca0d345fd462b8b3618ac3e04b31952622b46194a21898e142a1f6c3ed116919b64278a210cd92cbe415814684c7380c1314b2b951202ac5478491163a240c2f74b1d951e01545e64a718286082a131c85f0f46098c538400b8e32002a3efc7df0e3120fe42f8b1c8e4f1d54331883f0e4d229e3c5853f114d0d3e54c834e8e0725243814acf8bb202ac53440ff9b8e38646d88a890aae33ec59f8acf1c3229e407f8263188d2c8e5f088be869f194c1a74b1f88661f3458f4b218f962a645c18b1f8fa6199442782f68f4b1f344b284ab0f492c7654c889f0ca6300c7108a79069d17ce1d885f28b9317246014b15953225fa522c69316561dc2510c4ab1d4127665c184330f4925fe3e689650fa625fc17b47a58f4a19944ec455d937e26f4438855c92ff213c25586648c0725f44bf8602943f11e41c3499b951e153c1bb836e81a72a3c3c5807901a632b433341938f7e300c4cd853f0325285e20e869285ff128c26f82fe93473a84336499b883a04420c9c6151532064a1a7c13f0f9e1f4c17b884f09561992177cce5069d064e5c1843313ea19944d140918326266c6dd82ee801f007c00780908fcf1b2c3f3829e8fbf115c24b87de8a2f3a9428b466d9d4a19b24facea30a2d19967518664924f3a14748479b9d061e6a3a9cdbb0ea5137e75584de8fa73aac49347a59d561f4a251ceab09451dc63b887a48a0b14143d247bd97661ef2349c7710f791a4634986908f03302c34846998d321e023d5cc231c1d0e8e147873080930124542434f8f560e8a099c34f026522d645a89f4805f00bc54741e994ca07a2411c023104518a61a786288def1bdc549426b942e2a4a0c1c26b151105e60c181788a132f7c542418f8a122a2a0c6c18d031d1eae17c87aa8b9728845228a1e88c311842e54b1180aa2e5a572ca8f07060f6c2aa84790879289612a883a8df3289454946bb8e0e13f437c87490d762ab24fac9f50e590be617c829e95b7386420e885e92bb258c34b48a7883a1ff2295ca9314a6257451688a70a552b3655c85ca8d5b2a4451686ac95870bb43f541299852234c0944aa38d26340a2e4c66b113d067e202819f08b116962d285c908dd1c3e2418b0a8a7f10742cd408d95220b4404645098f4e1c3c39844c78a7e131c26681250a12082a541c2ed0baa13ba14dc29b151d29d66728c9906762cfc4f64a239c422294601464f8df6193a123c2e1048d1f5624286490fa91b1e54586c717750d3e299830f059a0dcc1a746df80c21b82328c651152511662ae86de805f01540178368811b116404646f794461bda52bc38b0af1216e656885a943701ec1a24a1792da2c544b88b311559271e38389c713d2264a4dbc4dd0999098e672889b1722098c4db485b950e3264372885a942b178c2ec863e92af178c36747f19622255a094c12913350e8e54483a30fe223a419d4a0d939e1bcc4df43a38cc62a22046ca910746023214fc6cb053d24fe49f820a9417011454149538e321f8a002c38d00090b3e1678952940b0de45b749e192c6319a49fc2e5127d2616614812106751a6e34d898493b31e5417b4905898627623f3c90504391996755866484d733ec432826b17451a7e34f87e693b312f434149d79526291455245838a8a160a4e5c5af13e50b7e06482de938719045448c1d151d19f6249867c920b24145d649a3909e0bda4d0c04106f2) (q (ReplayFast.packedGroup 6 0x1ac38387930b0211fc41082530e6a1a8c04286bb0726015459442c38fa60bdc427866517062a643158c030732380a0c9ca8b138632b46d883bb0c8234946148a87069a14041e08277095639fc0f287df0fc6056434785a11c823a3c547837b1522381416181928a03154427243c1825e2a3a0cdc533061e175c23483a5160a14540cd8b7513e6202c28084f304ce280213bca87151609dc0978a8e84ef02ec3c78791155a09da1ddc3ab00d505764fa89a302b9069e2eb851d0406032c28e8bb10c25021619e88ff0109069646e89c3195a34943338cbf11a626bc0d381a510050df6192853b008a0c3c1d38469074a27f41be867710560f041dd837506ee320c0a1813c82bf07f40af880a8a2f2a2c3c981910df9066e299831b0a2d06560cd819502322c3c283838b0dbd145e326807506f913b654c83ab1c81041e580810704fd01ae0358a8889bf2a64251cadb01e10f4e088859b0c2a2a643e58b830fa619940ae406b951e2d1c2df806b15161c2c389406397f2018a126ca8b0e0e184c1c589ef100200d45e881c10f22093c2ae8aad117e1d6c390824c87232a2c0f2837b0f62270c656864118521f7c0908db11a4a25d435186a514ca2a1c64d88bf183225c45de84b10d2221cc49281590576390450384330646227c32f41c1900200d40e043619c4229e43e689650f121e343cd85170cda0bda0e0cbb917ce202a031c49101560e2c12a89f917b2018c040862282bf031c37e415d909e0bda072cc29195a34941a683d280d701ac3c240d387862a2c22f80c90cf2187c042c38b161d01ae2df8a8f1516270c2cc8641168e228c3558c2908ae0dec747815d1c0607946d88cad1a4a1e4c51885e101a60f442a284ab14c2057c73f81c10b7e057454785990c822d1c1e88e030d56228c06985450bc229840af806b15fa02145f782cd0d3e15842a7836306c2032c1c88506810b3a3c2558a8f00d60c3472085bf02ba166454589c30c822d1c1e88e030d56034c2a287930bc229840af8e7f06f634940908c29183232b43ef80e519361a440ac8db11b8e281c19181e50d1e1ef430a87cb0e0e10cc44f8c030b362a645c1866509460bdc26f8ea1112a29e43c5807909da1244188880b010a06442248c4b06c62062276c9af0cce33ea0e0c6ed13ae293c4a981590d1e039c439830d1b8e19aa073ce03151619043c98a310d56228c06986eb12ee10e437685e114c21514022870703820f0c07388a080d72a2c2cc85bf02ba2a3c5a383d11c061aac45180d30a8a28c43c985e114c2011438381c10156124422d88990c7201ac45a87430322312c37186fc81cf2a2c22f848b0192039c30f838b155d10ce4e18cad024230a4692828b11a624d44d743cf88be0324501834882bf228c54587070f26218c518886d12c6232c5af85cb149e19cc4c583f105a6211c4c487290c7626fc4cc80970cf621cc55686bf04721d244ce851d02be1bf2072ca8f151616642df87930c822d1c0ae8e030d56034c1e88707100220dc19e87af071602ac2488191079e0294072874281a72a2c4e18cad0c82306462f85e118521f7c22b81210e0e3a3c0f28db11a4a2a1c64c85510dca20dc3f1833d13b61a1c27287ed19f639fc0ac838b09561a3c1f0890701a604442cd87fd065a2e0c219866509460bdc26f8ea1112a29e4720892509d916660978a8e89a70a144a043d59a4a1f7c3f1815907c21a1c60c866887a7154427243cf95161e4c377880111fe0cf43d78c2681e3386442c40e581ca03c21e6c68d012e22d20aec15d079a07f453b427795161c1c5a88a87139e2e7413b86a50e7e184a1e6c5bf151e2a2c0ae8a930bae0f3434e83cf08b50f3654587071526277c27186fd03230e2c05580c70c2d057654581910e0e2a3c23485bf0f2622b41e689ef12da2ad4453870b166226e42598bbd0d3a21cc2f1815d07aa1ad21e6c5bf14622a2c3c98a8f168e0f340c88a8f0586219c54343cd8e0220844aa42c3951611a4168833d13b6208441b838b0d46241c51a85af0d7626820c8ca8f061e0f34022867706ee0dd42df89fd07aa0f2c1e982c310ba11a454583250d3a229c549846d1016166426985fb141626ac6418295050a06421e6ca8b11e607f45438a8f0b7e217440088a71526175c62b83cd08b523ce5458a87151e16fc42e8801114e2a4c18787db0dd20e2c483818908d214cc5b2485d91e6217454948f3951e219c5458a8f150e276c19e838b120e23e2453ca8b0f261b24598482195162a8c4ed40bb9516200438387db01762f443518b9d0c6215245068749104120de54587930e0e0cf44ed818513c21d244b5854883132a2c2588188832314ec09e8265056106265b8818903221a8c3cf40c79516016c0638b288f8f0bb42488a5d16691dfe2f08c55134d1696603837b18050b962f082e5081200cc034440d8a7e0cb420687788a070f0c281458389c61dfa073c45f008a0c345cc40a58e86029407344ed94c20c340e78b410736159c62082ba89d713dc27544d38b4a2a4a206ca911c0a300c45343558a8a22b40228793061226c4079860d023e047427685610a9e160c4808439148625dc61d81d506aa20dc16684d3078504964d883090e0e267c1af820b024a21cc3e389d8824b0b8c0f0863b09da049420640f1808a26c407848a183aa23bc06a88f31141) (ReplayFast.packedGroup 6 0x300c315832d1c822a6438383b11002057c2488551114e2c1c1d98035061e0034299820705760214547864109220e2c4fc8be502b6015432140858c26032c53281d50a92297442a808513de38b47178bc71222051c370852100c23012042c07906c101b64ba81910c2501665438a8b00160164547870700d625d430983b30762064202ccdb11516079469289c3195a32641528a870dca2eb44a981590d1e2004005806b00b222c4355806d075601aa036ce410d1203945aa81890aa2168473f86990d2618542ec8a8b00160624547880100d622c4344800d03823904299830f0d9200d41bd806d0a660c3c23482d10a2a0f141de8b75139613841ba887f04ce17d42fd816f0a5901b67018c030c5613b40428a8b0016070403588010d921c1c03680cb0c260e2c12b8681070d01b654589c3001600d43838a8f013e08f40c48e7f0d5627bc035806d00f20adc309836103d207541fc883d032a0832042c0850f222ab406981e905a61a0c1af8b19099615f42d185a91482099414e81a081a701ac4588a8b151e1c1c494846b0c520e1c0ad8b7c810b2a2c400800b031200d454787db17a207a4169868306be132c4fc40598a662a3c543800b00d62a4418d81890335002e544800b151e04bc544400b9516270c3208a8f00b212441768cad00162a4c60c8c5f1852115c0358ac70b6639fc3c9837b0e0e07946d88d2508f602ac2f08a911c06290c6e3882118aa03e43d880d31c82226a02cca8b1386190461484570242002c0358a93158e16cc2558e7f0f263a3c547837b03ca36c46568d250df22a244a980e7151e2a2c005806b15262b1c299830f05761e4c38380591516002c5498793151e1c1c40088210f5e10d404288f915210166543804510ce2a445218aa5087226cc4bb85e303aa2984592861314b60f0c574868d0c520e2c1a6816900b1039e0ac868f01de219c5488e03154a039c5278873061a371c33540ef99f62a245498641151636c46928a870aa21e1c41084e50b4210d43df8a911c0a01e450b87ed0819002e5448a8b138632b41dd864118521f7c0908e8f151e0dec38381e51a4a064c0778e7f146a12ac4338e031832049416181771c320f6c0d3849114ba2f1c1728a8f01de28d40bb8a8b13860eec320870707b6069c2488a5d178e38641618125195a064c4338c1918be380c2558e7f1852115c00587df1d1e34943f1868702b20a9a172cc9b0d220b940ac8dc7146d05de161812507762a2c4e18193151e03bc4338a911832380c2558e7f195a190461487df0242390474781e51b623494355817703262a3c077886715221aac16181251516270c65683bb0c82306462f8e03095639fc61487df08ae04847208e8f06f607946d88d250fc60f5434381590d1e0f4c6018dc7113d05de64d869102b21a3c17283e107a6371c0bb42e593ca10ca161c12507762a2c0358a6b03262a3c07788671522151451a80450bae190438387930762160451882e500d616041d88591151604941dd89c303262a3c07788671522306470184ab0a8a28d473f8045195a190461487df02423904747837b0e0e07946d88d250d560bfc03585910b022a5c54785d705862a2c3c985450e0e20043d7808507261cbc52e81ed036a1c3a17fcc9b0d2205643478dc7140e0c8c0bb87bd0c5613b430a8b830f96199417f8ea1112a29e4710878b07f201e40d38a5d0726008467d81a485cb0e0c05581a705da12440c8851714ba1f6c147839301f20f1c172835482ef2a3c4338e030a8a0dec6d88c03113e10cc0aa8670824b04bc54740ef8bae2a2c4e18cad0776190461487df08ae04847208e8f151e0dec38381e51b6234941d38dc70f62306462f80ef1c320e0c1ed847b034e12440c88e0314ba184c26c8c9b0d22056450383230a0a33ec2e488e902ee227c6018e2107d62a2c3838a8f0c820e9c07783db0706064430986a30d4a18c426c81a709222974055847b00d629ac1e08193008a175c2ca851701f20a3c5458a8f09220bb451f806b14d6267c09283c705ca082a1f5c34f14f222ec5e342e5985a2b4207cc8f705c903be03580ef0732380a077c0ef07820e9c0c985d715160eec547870700d60e641d983b1034e064430984d919362a3c1bd8a8b03ca270c6e387b10d5636c4692806b14d630643208121195a30a43ef869102b2281c19187bd1d1e03e41fc8a5d07f60fac53f8a3f008a33ec4748177113e300c3158b490cce234443e88910bb60a1c5398a51041618341698c0e89b32a2c35286a30e0e02ec4548b9c81f31aac54589c3195a190460c8c5f03ca2a3c1bd8dc70f6230a43ef8457024239046d88d2515ba03e472083d50d0e20fa07ccc9b0d220564503832310be0d3c53c8e211806227c2ab8b3f11d233ea077c3c115160eec0358a6b10da2a3c1d381930bae1c1c3c985910b0216544b180ef0b96218c54b8b5f149e03e41f883f3092621c4437892d04821a8c35f816d133a29040b784d90c660a5435943c180d60e6454843a7832601ac5478555064a287a0d2cc9b03490d36043851d00a619ba161c29d0d6109de192830f074e0e942368c59101617ec1be41939516270c65683bb0c8230a43ef8e411d1e2a3c1bd806b03ca36c469287e3069a05642d0868f04ee39fc25583c10a021efc0c98a450c2a1f2c1618277151e28d45458a871002))) (q (q (ReplayFast.packedGroup 6 0x17643ed8a8701a60c945488bf90a6a020c53588ab033a0ed432386d90316149c030875d02ae222c0f581bc810701cc547806d0fb62a1c19283db0016184c054812f17f227bc248809f0196190405585d901ce149c5a383b30afa0e1c0328c8d028605b404180ac81cf2a1c54589c3001601cc03686130d461a9429a8a8f01a62a4449b832517f204bc532804f13de17641df87470472065c0a58bb703aa06ac0de816d10821d740e58af681532b8457240858bb201b454884e3073216bc2a180a903fa1bf43ed828f150e14d4042801f02a206fc307882a81cb0b1458940e3884e29c2069c07309c602ac2ec806d064a0f6c248855f17f220ac0a1888d013f184c2f280cb14b902160428a9080e72a2c38380731522228c005893700da2a2c04f870310d206bc202861303aa29943c7879903161bf443186730281029643e8764813f04bc547407380e6138c2ec8543040623ac5474085878607f42d786130dfa032c147839d0fae287401d82c680ef2d344258a3f010901ce036800b15162a1c37788010dfa07f43c9878f0f2215c42ec807315162a1c377806d10021bf43c981fd16fd01ce54889371146074449788db020221040ea861280db002c54589c30716206c599806d151e027c54880730016027c5488937151e01b454589c310360e2c5ec8061014a1c2c0d780d301ca14d4071407387b617640558491018e2f64405806100aa27e412a824f01020cfc53583ab070e08e403b807313de2db426a80d30eb6241c0ea8535041621040de82e102021dbc3bb85da81c7029454780c70bb2027c54888a300162a2c08082d31082192c40589f901c601cc11c88fb03aa14bc489820881c7192c4058387131e038c54640e5914624dc40e8813166631f447188db02fa27ac3a0892f19021d6a052ca8f018e124405585d9013e2a44451800b126e0e2c038806d1516206c190860101920eac41489690072029408e870b035e15941bf8a8d120209141698c7d0201038e3a185c518c5027e54780c7013d034e5458a8710022ccc43489d5102e29944b784a50f3d027e55b8300810f24dc451884b147e24ac3738571010b1d0446c88d480e317ec2ad85d280db04bc547406b8d461a940ea8631108622da01ac03514ed01662eb8a8b10360e2c0058b3b092202ac0638bd905da11e41c3805511322cd454888a3147e165a01ac8611015002e545806b0e0e2a3c005803500b22a2201aca930f262b1c4b68c350e362a442e28a8908d2219c1688a87100200d447f87db010a1cd41c58971181a02ac08a830f01c617aa02cca8b1386002c4f78a8f0e0e01ac0368e1907322a447018641092201c40438071138601ac036864101562c1c1d883b300b201140058a8f0716031c5ec8bf9040e01844fc80770a8a027c035807115162c1c005897502bd027e12687f2810f184c065804f0d461a9452e8dc7117e0e4436c8431026a1982038c06d151e2a2c035864109220ec41d98059008a002c4f78707061e0c94415808717f20c7c5db814702da0f0c0698a8b00d601b41d58641151e0c3c02c8045063e0ec41d9882b064a021c5fc8147078608e4055849107322a444588b070e0e0e2c12a809f17b204540428055019624a410587e500e20d6420740d38c2615e40658506815b295c105409f951e01ac036864100b20c945fc83b30762021c29d830f01562c1c022838b13f2123c039815b08160a4414280e90486039c08a406d80b201140058a8b13861c1c0358a6b013e05bc04f8a8b138601ac5358059008a002c5478707061e0c9429d80d3152202b40358a8f00b22a2c4e1864101a62a443558db103ca349404f8c9b024232b461487df00161c2c0368c190d2205643478e03061e011418f843307c20444720853b064a0e2c67d81a509ca1fb43158a990ca601e4077806b151e016454580d315220c9404f804500161c1c258873d03aa0ffc1d983b1070e03944158871173e2d6452d40ef9cfe0d841fc83b307620e1c5ec848f1056202c02a8147173e082c1488285136a090c07340ad8c262994077812503d207541698001015a0ecc1c3821b0afa27020b7c16f10ce2a3a0b7c3ff0a8a057c3098a650d461a944b888bf10e604920afc0590a8a01ac1d883b3151e031c103880b13f201dc4434125952227bc54587070f1e1b6435b818b08621bf43ae87b50f6e06b41f640ef896216ea073c0e106910396545800b096201ac54780590c82034c548873d03aa21b451f895b102629ac385806d0a760c3c02289ef0e0e303453689290e0a27141f9846b0fca13042618c7d04920394101820518da0c541e640e58e6e17d42fd84d303b101b619283b7101601b2069c325074a11b4405837d0ab609da04fca8b1386190402c800b151e1c1c035803510ce2a44042809f1516002c02c8a8f0c8201ac022830f064a0c7c0e080d307162f6420083ff00aa17ba069ca8b00b2002c0c48707006a184c0f482d309b5027e4ba8613158a10041ff838b018e2f94030824c810b2a2c438886f0a921d42036c30f0a8a011458483b9076e0b541f78aab132e21342ad89ab079d01660058a8f15161c1c0358a8707660ec4036806b00b20e647018db11516079469289c3195a32641528a870dca2eb438c83ab0fc605643478e19151e0dec54888b10c82048461483d50a0a002c0c48e7f01ca) (ReplayFast.packedGroup 6 0x14d425f858705a61f720c1c88902aa0a1c35484c70a1624320bec71b0dda178c17e4177951207ec2ec8b5a82df2a242ec81fb16b5033e0cc80cf1191057e33e8a9282b70c84547414b8a72135a0a3c1fd03f61c6a0a1c15504490506547848505c214d40aa83210b3a15541b74135951e0bb4242847911061dfa092c96d0c1a2212091caf502120f62033c0670196017208aca9d09360e342cf4005883e0012080c6a115150016166800481df151c48540e38a8e275407140e991722a4a073c2cf1521030606083c281c70c3415d40c78eaa021202cc05902a6132205dca890bae2ae205cca93118a1ea437f40879512155c67d8ce5092e0a8c137808681632a1c29a8151037a02c424340b3813e2a12056c9c3150902a614380d70745029e4a787a30eb102966d8837b082e1ec204fc28f050e11fc543409d951e124415089b50415021e149873880ef39fc5038e1900ed021618189ec81070c9c4064077913e1efc3b8861509be1de2039c7bb151501b6543853b008a06da031c08f023203d202cc09d0165012e09b860d0ace2bfc50684ce809306d430e4015802a2a2201aca87050e0114417401580162a2c03687070c82016400a85d901562a3c2488035151e00542ec82ed15f500d601a8b7914ca13543098a6b018e18d40314035951601b43208015151e12441ed80ab0bb20164005870708f60e0c5a381a7143206445358a5d146a00d44348a8b0e0e184c35285d910a21f6c2168a6f16b100d607c83c30416044c216805b02021bc450f40159516002c02c806d0c821c1c4518035151e01cc26a8ab101961a8c3528495033e29742eb804b00ee2a2c0368059001601cc4e1864118320af46928cad18521f7c62f8457006a24dc4518ab1129206bc4a280a50f0205646228049151e135435186a5033e371c00a8e031cfe1aac09080831516002c45184d5120e0e2c35287db16b2210408088fd14e5020e64d828b0ec21f042d2866719f501de5a085671326151c46d871680e700542c7404b914624dc4348707150e0abc4ea885105e2195411e8b1b1091005602c88a31516002c0368937035e271c025806d1516016438585d70016034c5438a8f146a1c1c3c98863146200d44518937035e19044e380c909160b7c16a80151516270c32082df0916032438587070f26218c51888a3001624dc0d78869138e1a8c352891d052e020c27d84b303c207bc12081f511ea04dc4c589070246210443c838b053a215c3668723133a068c0ed40159576184c4a283f3071631f41248b0f020214bc5a0860d05a6020c2a78561016a00541098b6316d5012e26a8ab10d461a944a28082806b2a2c005806d00b2228c3838a8f006a214c5bc8a6509aa02a43094035951e002c02c88a30c8228d403b8049151e28d42eb85af0c8201cc16f844f010a0e84545806d0c820b7c24580c90b5e002c434870701a621442378035009502160538a8680ef135455880cb092a297403b408395161c1c3c9829710c6124c25940778bae0e64215845a8097088c587404980b2228c545800b00da24dc0d788690e0e271c35382db16a2273442585b912ce2a3c2b389f103aa021c2eb8ac51576184c3fd80c9128a01dc4098c7d0e9e2a7c41c81011536117c1248097009225cc1428c6d023e209c4cf844f0bee0f0c171804a80b32a4402c8399168e2a3a02cca8b00da002c4348707015a01645bc83dd14ca24ac44040599516270c656800b00da190461484571c0a02140568c1918be0af454780bb1c822a443ef812110d21c1c4e38d251d1e175c25580591cfe2d9c0718c9b0d2210cc0ac8757013e270c0368641001602b460c82bd195a30a422b8e05010a317c54780bb152201645b380cb0105027e309892b0716204c40e893d013e02e46e387610b4a0f4a071c08515162a44383880101c62a2c4e18cad00da19046148457001602b460c8c5f10022a3c51a8e05010a0af405d8a9100b22d9c1e1870701ce032c320838b01560452073c6fd03fa2dfa071cbcb16fd0166545800b00da21a438382db16a216e44b3856703aa016430940bb9516190461487df092e1c1c6928a87055e15441eb81830d0e3a3c51a81590eae12ac304856b168639fc2dc818d16b202ea056c085015a2a44545870708961114229844f151e00d430980a996fe0c74063880a806b2a2c036864105be16bc00588690e0e1a8c35284590f3a28d42eb8035014e016c543850702322142042c0ad15222a2c0368641001621a4383857f0b22214c45c8589151e29840548a8b001601b43208853152202b42c48a8f14c2032c04240a98c262bb4248838b0151034e545886910421142053c0a705ad02b654880d3152216bc056839915d5034e23d8a8e815b2a2c036864100162a442d788690e0e214c45c8a8f146a02b4545806d0016214c2eb8a91151e28d432080cb010902b63098aed09220e2c1cc80a9906a01545f2409f99f604844e18cad1a4a199c4d781fb04fd021605587c681070a1c0aa8095073a08c2039c3a10bae1fd41018583151d01b6545870700e602ac2ec806d00162a2c30986a5151e0f6c248809f015204bc0278a650106021440b81fd0f1e2d645438b7f033a21043d6832501ce040417984110a4e102461680e3040d020e545806d0c262a3c03989c30d461a940978a6513de124406586410156)) (q (ReplayFast.packedGroup 6 0x2a1452e820b18222abc1c5809e805b2a3c0258a85019e21cc545804f15fa036c2488047151200b40f08363142201cc1c58be4805b2a1454485d7026e1cbc01682ed06cd013e00a8a850032035a025c0db09220054542804f008e231c2488a8b002a16c40098a850ace1c1c54481e30bae04d400b8021059a0dcc27a8477185602d402d8a87040e0614077804b04422aa44de404f826a013c06bc021151616c454481fb0bae2da406b801681b700542d88a8503c62a22027c1350535011e54580150b622a144b6804f02a2011c37d8a8f01b60424439887110de319424f80a9151214c415d89ef09f90426009896d12e22a2a06dc013150a25b45478151019e1cbc016837902360104545804f002a16c452c897110e621bc63288250212127c0c380a9092a181428e80db1491011e0a88a8b009e004c4b680cf002a16c45428a87050e0554022854506d606dc4b88a8910e62a3c0fd81e3045e2b8c15d81a9111e082c06d8187092a011a0a8c01312da2de454541418716027209ac019003a18e2091c2d309861d32067c0cf1515045e4b687f682130ec41e840f3950a1c34379836a819f03cc54788ad151200540fd810900262a1438386d30d4216c45dd86c7019e17741a58b2512e226e424a86570ace0bb44e484d10891042600a8013150a1c1c36986a10b62117c5dd86c7019e07f44b889b915121b4454785671392023c12f8a8081e71a844568013126e13544348abb0c7a2a3c24a8ba510a61c1c06781e105da2a2426881348027004c544401783f6005c03e80f3150d04160fd837906e6005a081c0db044d03d600a85b1150a14dc00680c301260e1a079ca8b0b8e1882009ca8b0026013c0978a8e80272a2c5478013150e1bbc2eb81fb061e03cc13f825f0c42290414781691602283c0818105088503ce0fd8a8f01760c3c2aa8b1d053503b624a830f03f602ec4c14013950a1d145478325070e004c3604015802a2a12060c0c10a0d03ae22f8628819f284434540c38ed609ca05ec49f152502c600a87c2812707dc62440838236292a032c78b06a5018e08d8a5480772a54549400180022a2a01cc00b097214c2015c287029e18442e18af0802f17b41438c3f182100060dc8001150a10fc01c800115122a140b78017012617e42ff843f005500e601f811b121d00ae2e28a850192060c02240018002056c542882908bd00060b78001005628c400b8a8880572a140ad80c902de10ec2258a8902aa14d414384410056050436b83a9002e1714444803903ee189c032803b00c603ac0e14065950a032422a82b90076243a01cc5090a620f0c01f80f2805705bc0008a2d002d0006542815b152211740008601074220a2000ca91072a122454280c9050e2a4422e8095182a092c544800102b6233c2ff806500c603d4015803880cb2a245428287152202543844039950a0a1c0a084e90246082a015c793145e05f45474001950a000401588ad14260192015c001152618040fe8a66800302c454280390362248c535815b115a230c45c8a91105a1174414860109fe1ba41c58a89005600042f0808281632a4c0b7408b951e15545614039951205dc01c801681070324143845d012a3054244839501562f24313803b17d5019654883571525005e54283ad00021d1421e4001950a0a1c549815b00ca022c45680170002025c04a80b107520b4c04140b18fba0c4a00bc3a9002e00441d680ab0912032437685e313220bac4068c6b15722384169810907961cb4281408b80ca2a1414380c91522117404a8c15015612242f082eb159900060008a85050e03240ad87930f4e1ea4308849f03aa20b404582870192117460a842b14e60afc105408b932a2a141438489171622b41d48a85062e050416e89370ae2144c3568ac1047e236c564406587522a1414380ab09120324549815b15ce01940fe83a9002e00441d68287152622b43768991101a23841698b5305590196548845d049602540618c150bc2019445c81ba80cb02ac244814705d61184559816301da106420a817b0a9500e62448a85019205dc549815b0b8a2a2405580930a6a00ac4568a31050e05041d68155060e0194542817715262a24049802b146205540a082870b8a00e42f68225011e2112032c0cf10f6019400083a9062602f449b808b03fa2b9c1128097011e02c45f28507053a046c0a8408b82aa0a1c5b080ab0a621634513811b012e045c3228237011608d2032c155050e189c298858d00ca046c119811682a306241e140b18fde31fa045c8fd082500e602a8a8e80572a1454980930b8a0324548835701160a3c37486a1007200ac1c587070df900e65428a9315220d5c14786e90d420a14064848911ca17e42ff8b6108ba14d448d8151016200e419e40b195222a14147828508ba246c0a88a9306ae1ba435080c9091223942fc85ff0a6a00e45428a9306ae1bf410c80b081172a4c5428a910b8a024c5b080c9091223940558a910b8a2a1422e80c9073a246c0a8860f0bf217fc1ca889d0a6a12240b0808b105602c424384c7067a2694286838b16d505862e28a8515221174064839d123605442fc85ff072a14d41ef8973082a04743424039871600e434241238b16189c41140938b8a03245178bab145a2a44143845d072a2bc4049812302c1062629a81510312171451084cc8313) (ReplayFast.packedGroup 6 0xae0ee8929127a2a2438381a114b602543838a8f0e12218c309881d02be11ea00fc06d028a2a440158a89150a006400f842b14e501b603680d7149a16fc542406d80da002c54282870056023c544825f028617140a38b6880db2a3c0978a88805700ac074806d15222a140a2800b050e026431b8a3d11ae002429581fd0b8a0dac5a78c6110550266544812f151d01fe022853b027a09b4105406d951201b40158637025e2a3a036c1a1150900ae0158145151e2a4423d8a8880572a3c0368555150a002c547830f00fe026414380450e0e28f44f780091522025433a802b08d217ac0c4818b01ca09f204cc235151101fe54782ed151e0c3c119406d95122a14143853b008a2a3c1878237147a0544542800b050e14ec0228a8f061e053c12e809900da1484293819900fe07ac0f3813705ce20ac3138c3c826f28f45428707151e182c09b8a8f00c212441b241378792061c1c585df0b9a09644a081fd026e2a5a0c3c7070d9e0f220a8c13d030e0544234887110de24645488733017a2ea42e2836b102a20c45a7852103320e2c3138b2a846f2a3c18782ed0aaa17844998232846b1784232423386be182a0a4ca87050e052420540e795222bb407342318f862eea113c6fb050e2a1a112c6a10c35057649384ab02b9086e1b9869e8433008c1654125804200740928a92842702c400a8b92841b24ec49b834515fa0d1a07fc00b01fd011e00580468027004c459420997962b3a077c9cf01dd06fe0df87a4826b006c09a405980b22a12041c0831509003e010800e840b16c456f8a92840713e451e414b8bea052a038c29d00e107d62d28a8e83df094c54941e9802a10d2058c0b11509031e67280c683cb32b433482ee83832e0c3e581c10cca079417b400b80162a120f2c7950026213a004c009152500ae0158a92822f045c54941db8ad22a4a0ecc01307a50576009815c83af004c51141d180262c820e6c0130f81072e4f08a928387004c1a741c180261f4a0dfc01312fd06f60098b1e8377257454941b990a62a4a0dac2471525063e0c78a9283631b1c54941af802619420d6c56f152506ae00987748353073454941a78026143a0d2c7831525068e0098a0883430d5c549419f856a2a4a0cec0130511066e009846e832f004c1d7419597b62a4a0c9c0130d89061e0c38a928323004c0dc418d8026299a0c5c423152506263088a92830b004c4764183802616aa0bfc8ad152505f60098bae82f7004c1c441778026163a0b7cbab152505865938a9282b7004c5c04151964a2a4a0a2c7e1152504de2bd8a9282672b0454941318026299a08fc8331525047600983f68227004c25b4109802611f2078c977152503964628a9281b71ea454940d7915a2a4a067c963152503164bc8a9281731e9c54940b38d962194137829f054602b46724009915a002202fc38b02da01840eb849880131464009896d1486017c2f18a53019e2a3c0098a890d4202ac06580090a662a1418782bb0922018c2f680b307161fa412a8131058205fc56f80c48167002462889ef00262a2435080ab150a124406580630a661bec05c81fd02fe2b7c059800d066e0312067c05f0bc625b40048a890df62a145478c5113de033c0048a8f00262a14299830f0576017c2f18a890716206c5ec805b00aa02ac36785ef03fa189c0bf82c509ba2e32067c61b09fe07f43d487a704fa2ab438e8b250eba04cc0b68a40818b189c072820a81732a24055849100c617b429985ef144a290414a829d00c205b440c85070eba01f436d811f0ed216f42db834113fd017e0098a8912da290c00486fb150a18fc16480b903fa1e9c55680c512da004c05c863f0f4e2ab40fe8a8914862a141648bc3001214cc37d80cb0d421fa40ea885501562a3c628830f0576124403183c3041627bc02f8112818b2c945478bc30c5204cc2e380a30bc229a202fc061047a1b82004c01300be25b437d8145115a002435086f7101e0fc40628a9f128e1b1c49840c59452274c403871081832a3c071874b1301017e5448a8500be22b44b68a8f0df63074565811713de2964437849f18961cd440a838b0d9e1c745ec816d06b5017e5478491150a25b437d89ef0dba2b5c43984bb0a8e2a3c15d8a8901822a144b689ef15ae21cc25d85470df61b7454782bb00162a2452e85ed1a4a30a424b8ce5054609bc0ac8557030a39fc67d806100be305c33f8b3f018a36c420b868f1b8e227c5038a8f06f61efc522805f195a016c00981fd0c4e18fc16285e314a61a0c1ac80ab080e1f245818ac71c82380c078871b10f6154430a8a99180601e44f387a4818b2a240558a25142a1ea43d38aac8183141c060811f078604745ec838b019e07f4111847f0e4a03142a440cf92da1bec36e8a85151e002c5448bc30b7a16dc35940c192da1bec4f786dd151e2a140058a8909762b5c439850706d2030408f811d06ee2f641c5829d13fe2f0c0fe822308fe1c940628548809f2a3c15d89ef09f9012e438886f0e65011e547837b1b8e36c45448557167e227c6018ce5024e03fc03c86ab178900ae04a802b151100b628e83048027004c5428b368027011c02584f5151600b435180130d4a0a5c3838a8f05c6013c0348a88809f2a142b381e115fe1b74331404b802a033c0098a8b005a073406585b101b62a3c54481fb0922)))) (q (q (ReplayFast.packedGroup 6 0x1bec35080cb009e2a3c2ec81fb0bda290405585ef00be005424888190b6201f2018c32d038100a600f8023807e2a3c0118373006200e4548800105c200a40198491151d00ce1b7803310d22a1c451821a80670b842ec80ab135a103c5358032809b349459f40298df62a3c170803f004621a41b98031000200540fd85b1057614f42a0804d02621244154839706da05cc02d82fb012600a4130825b02760452026ca8f0576151c17083730e96182a01fc023006200fc4818491151d00fe54788690a220aea011c03100722a4454780210046000401f804d007e00e4548800103f601a445885d90b62066a034c00103f6065c26a404d809a2a3c1b988b1114617642e88903017e1444341404d81d62a3c0108023125211ac314403f8042000401f8039152200c4547804d00d2000406f806f0e0e2d2a037c64f150d01a63838b1513790136547800105c207ec026849501aa1104222811c809b0dbc09c89ef00d100c60188001151e0c3c4398021007f159c3838b51137a151c20d403180022a3c0188039152221cc547830d01aa1254187837300021c1c4f7897116a228ac531896f0b620b343d984cf13ee135403d80d908c60d141b38221162d00c61cb803108c500e60008469012a16d410c40318bae05a44f14029816a256c0a684c8803f1c1c00080150bda00441478208802307ec361400180e62a24542801f151e0004147822718da186c1c58a850be21b4c16f400180e62a240008a85151e02340088a8702aa00c4543809915122a1400f8a8f05be1c1c01f8231123e2a44099849505da1fe43f580290ace146c5a28039036d00c601881fd01622da410585e114c100c6547801f00022a2403980310e0e2be456a8a85019217843fc8bbb18aa027201cc04d08ed00c60398a890002007c5dd8707150a032454782ed0bc21fe427f834302810046046809900da1ee44ea86fb03b6007c547830d00220acc08f4011803e023404c806d0f72159c0f7807315120004542803115b217842758011045e028a018c01f150a117c046809900da1ee42b38451018a275437d81db03de00e40398a89151e27ec008853105be0104037869b152216fc04a844d0061004604c808d00da114406289d50df6076c0f7807315122a1400f8a8f03ee07e4573822300ee028c04780cd00220f443ea844d0d362c3a051ca8f04162eec16f408d807201cc5448a85003e2a3c00581cf011a007c54480a303ee07e410786490199028e56c8a8f003e00045428a89001601cc0e7822f041618340b188970bc22a22046c08d011e27ec1054099803e1d9c04c88690016007c5478a85151200e403981cf10e221bc05e80a9011a023c4fd820a81330004542886900161c1c438886f017a02a400f887300e62a245478ad90bc229841cd822f04462eec587408d950a14c40fc85ed0126192406640779522023404a85c1073e024c066403980e62a240368a85003e033c04c800b08be01dc0518a8f003e2a14544807300da026403b803881472a1c37d81ad139e1d9c4cc886f12421ccc2e28aa102de028c0b082150455028e54881f712be02b2037ca8f090a0bb418687eb0bc2117c1058447011e028c22688c100de03ea056c3850c4d00e6022830d039e10bc01c8a9103fa2ea204cc0cf0d2d01de0368a85051e02a4143818f01b62a1c55681ac80e72a240368001150a007c5478073051e089c398818f01b62ab41438a8701c626f42b38bee80e7000427a8a8f00462a240368a85003e12142f081b50e0e01cc543821b10d2271c03b8577112e26f40b4854713a202643e18bbb10c6184c068881d1212057a04cc5e109ea225c2e28a85036a2a1c10d81bb01ce17045c6813305a621ac08688db047603e203bca89151e01b4542801f090a06d43838073150e086c27a806d10d21c1c54485e10aee224c4de40738ff2178427a8a8f10120aec1d6845f15e60dcc0608959024a05a418c406d951e00040978a888003007c542806d00022a1c0048b3680db06e45428a3d003e2a3c0e7830d08be1c1c59b80d700122a1c5448287043601142a281550bda20940db8971033e21bc05e80c901562c0440a84ff071e094200fca89150a007c543804b151e2cdc004812e80972a1459b801f150e1bec06b806d019e072c550804a80db05146e3801f150e07bc67285731b622a3c052837b00da39040048c99054a0a8c5438c170fc62a2467d85570cfe0c0c03b885b0ef901b60a28db11b8e007c54381ef0ae61b9464c82a5182e339415187e3195a17f40638a070eaa1aac0048e41005739fc547837b1b8e02946d88ce5151233ec2ab8c090efa227c3df8a450c2a1de454c859b0f5601e46928b76803f2a24542801f151e02b40aa8805123e2a440048268803f2a3c542802b10ce2a4406b801f00562a2403680b901b62ab44948d25151e0dec7018db11b8e002c2ab8cad19ca0b641378cfb15221f9c33f8303140e0c8c38380b901b62ab408b80a51c822cfc44f8c03148a18ac54c865305da2a1402285450ef2083473f80cf096a0784034406d9c062a44015800b003e2a242ab8cad19ca0b64547837b1b8e02946d88e41175239fc2a281551a4a0a7c03987e319f6056433f8a07167e1ae444f8c03148a18ac30a8a990ef228f410289b712ae18fa015c01f150a21a40a289c7152200ac54781951511) (q (ReplayFast.packedGroup 6 0x87c031820a80632a2c51e81b112e100a654c81be804b15b43ae875b07162f8a011c1fd1775001600181771511000e00181fb1511000e012801519ca306436582a3151e0dec1768e4100d22a1425581a7033a380c535800511a600a40018a8719360a641b581550e1a151410e8cad151634945a287e30a5217f40ac87550e4e1d5c6e387610eda008c35084d5008636c425a889f1cfe300c522862b0c2a2a640de80468047087446985fd0e4e1b2c15187e302b2371c3b687610a521d5c1bc8069025212440fa8c0706ce2e5c3158a45070239fc01840038de615cc01280150b6201440d7814d045a0594547800506f2067453582ed00ce21cc001832f065610dc58882168007371c033801519ca306436582a3053e1f8c6568029151e00141bc88d30006067453581a712c20bb40348a850956008c02a8a8b00ce21cc0348015019603544a5894d19ca1b2c151829f0fc62a3c69281590ba232b4542800511a6175440d822500ae1c9c2fe8c990d5e1cbc0f980a680af2a3c6e38069033a29ac03388730e7624dc052837b034e380c6d88a07064638642828939005200141bc80030baa0bb4720889f0946300c71080570ace0e045bd81d080af0d9c03080a70e3a0d741ee8a7900ad015600280250611008e62f849100aa020c3aa80850d0e2e5c1b380cb15160cc46228e7f070213540118db103ad019e547800506f20bb41548dc7002a339436582a3053e1f8c01285b100a206bc0a6822d047200a427984f1150a001400d801d151e0de40208003033a29ac0d382ed00d2159c2b0838116ae36c441280a508d6119c238849b016209d430e80b719f2027433f8ba5060621bc3af804d03a212bc0334051800a2a3c1bc82ed06220144248836c805300540ce802500ee2a3c0028379150a0104014802501e617542bb8b5700f6151c4de8873104a11ac27e819d14d6069c2d88097010201440d7814d0c06132203bc16500ee0e1a040c37905da12441b6407b802a00a401285d50aee2a3c0028379150a01040ce8a6b0b62019c0ad8077951e0014028831106f20bb4248836c80cf03cc54289cf141a2dec23a897d0d062094235812280532a3c0028379150a009417685b1150e0dac0aa870d0a8a13245a28491172d001600a85b1004a04c40ce80670baa2a3c1768a850c1a001445e8153045a020405784e71506256c2b380f3141a028427e85e7036d00162d8802502620674033820b0c1a0b346158a8701de2a3c17687d907ca0fa41af80290baa1f64212800502ea0e2c54280f30aee26f423a887305760db45538061016e20ea014ca8f0c1a082c1af80290202082c00a860d059a30ac54380ef151e0bb43ec8427033a0f941f481a7004a17542d88a850216016c0798577035e26f411c814d02ca21c448a8987012e2542033c01500cd00a60348015033a29ac26a82cd18562a1c01285d5151e16c407782ed0fb20f9454280f30aee26f443982bb1206266c1b685410ac201840494025836604c40ce8a6b150a00541468283157a175454785b1036600941b9837706ea0de42f88a8902ea078c618885706be10a40bc4025833a0ecc0d38e03150a2a2c3838287051e2a3c1bd85d515120094439846300ee05a45be40259512069c701819d150a2a2c3838287151e0dec0348029150a2a2c547886f00f6075411c8491070e11dc012803680f701ec547402980ee1354494846b104a010401440779a4a00546728c190d960a8c64c821d0a521f8c0ac806f0eae2a142d88a8903c6155c67d8a8b150e032c35086a30d4a30a460e8b9d0242124465680771cfe297437280910ea62f1c3df8c03039a29944b84093951214c43ec800507d21fc203dca8b150a124409a801f1511015e74781c2804701a4020811b01322a3c18688a3016a21cc03d80930e0e00042d88a8f1b8e228c26a80a51b62252c6148949128a125402a872f06f20054452812110e60c3c03d8311061624ac10089391832020c692851d029a02e445184d51b62371c547807b10e6020c6928001002a33944a58c29092e0a8c0908c190fc60564503830b0a3a0534188892b1272080418787070b6202944a48945092a015439783790082046c4528057114613546d88dc7151e01ec43980831a4a000400a894b1852048460c830b0a3a05344958939061e1c1c2d880a51292251424a80550e5e0de445280231cfe132405689ef02cd015e5a8897b1cfe132416880ad1c06015c1918a75113e02a205ccb9706ce39fc26480ad038a071c38f40b5951e228c26a83790082007400d8019104a11ac1b886388163038408140ad9b8e339424b82a30fc6056450385b10d56079444f87bf015a39042b38381137225ec1688e03180607640e68e9f0e5626344098772815b0bb41b340a98b621aac4dc897b05a2380c60181cd07f6100c10140a39146046c0208099151e01541bc830f014612541b485110692243c26a40a38236010404c8a8f061e228c1bc8abb10490266065890c8127228c59e8082804701541bc870705da2e5a00fc023003d0086143801900420cdc00f8a88811b11ac3464077995a1542039ce0515221074088406f951233ec32c4069950a2cda02fc86900721142027c00b002a034c549403f892a252c52e4031953200c201cc0f1018a075400040338df617640198873137214940844033893a) (ReplayFast.packedGroup 6 0x546728e411512155c67d82aa801f003c01240318b6a004c1cc800f07c60fd40894027948a01ca012ca91012a0e640098a91050216d41fa819a803b2a3c6928003002a339403780308007011c00140079516003c00381a71521003e0fd8a88800f0004547830f007e001c2aa81711511001e0098a8f000215540208a87000a2774007801d0bea17ec0038015021e1bbc01f84950b6a0c3c542802500b600dc013803d06d217a40d9822b05ea0a0c38a894104921d8a012c00700022a3c4ef865c801f011c003810f000a004c01f8a8f1146000426a8a8513be11a40078a8f13be155400a85b5061e0bcc46f860b00b60ce410081ab009a23c2007c06b047206ac0078024809b01d411440418026011c00388a30b26135201fc0470026228c6124007800e004c5478001002a010402680cb150a0a1c544803f161a0042026c0470026228c26a4041808e004c4518c24804b00040768a88803b001440381c8800f001454389dd0dde011c00988e7126e228c26a8ab110d21a943518949128a204431889e90ffe2f4c0e485750ec612b40038a9e803701c41878015127624dc3f2814b03a62a141b98377020a09c402282870b4e16b40468941011e0a54158820a803301c429d830f114600540fd80050032169c1308ad3012e245c40f802480331cbc0f881ed06f2007400d80190a6e228c002852300fe126c241859711fa304a018cc51053d001e3038813000e1af4239862c804b0b4c5fb401395162a2454784910026000400a85b1150a07ec0f181a3030a01c42fa802500022b945fa8004804b14cc18782bb004a082c2988a73084210a414183e70f2d00961878533002a16c40f181fb000a006452e804106f204f448280b08027005454280010b621a8440d80250dde1564369818d009a1634519804f14d616140098b5d000200540c685f50bf62a142d88a8f00622a2403e80c30a9a2c72028cb39151d013e350881b0ab216c40be4013808e1a8426a8012809b004c0238001002a1a8440d80250ab206345428397000a054c0a684bd09860134535805d09aa0c54341835f151d0136350881b004a15642d8817c802700040098a90804b00045428a87072e2a3c012882b07b62a22012ca87150a055451d4005800a2a3c2f9830f009a14cc01280150b622a1428f800d040201641cb82fb0aa627dc1668b1d041501360c681ff001a05ea012c0250365012e315853f152100960238a8515160004547830f004a037407080cb002a16c402c8533050e2a1c1478131009604c42d88585030a2a22025c19b14d601741af862906a20b441668a91041624dc49486ef0e5e21dc43a862e804b2a1400a8a8b0002012c2d88533004a13cc5c6890b0306016425083c304f614940c080f51511012e2fd85cf0325009600a8a850b62016455e802508ce012c166812d009a03dc0a681ae809b2a1400a85b100b20b3409684670992163419a890d00821dec24084a680972a14545802508ce00042998abd051a27dc5c6812b01ee06ba012ca8505060a3454580010b6214cc1438a8710ae2c2c54e86fb150a2a2c0008533002a2e3448585b100b20f0c19a84a9151208442eb8a41150a2a2c0008157050e2a1c147816d02d61da438a89a90049011e5458191000100ee3e7815c806314cc15d402b83f62a22000c069000a00e400080d715121a8454281a90dfe178c01589250016012c54782df03c22d02015c069007207a40008c1901ae02cc544855719ca33ec3d086a118522a1409082f90cfe0c0c1988051006206a402380951c06055463485c50dfe002c7208e7f0096371c622854500761d8414c804d00d21aac54485570166339467d8c29150a048417c867f0606390414c88ef195a077c0d28c5f0efa36c42d087c5135e00aa026ccad1c32317c2828615091a1de46928263153100ee09082f91a4a01ba018c0511cfe012c0348a85150e32640278ce500aa36c420b803b01fa002c00280010086032c6148c19151233ec0908087130a1b542ab868f0efa16840268e41151e371c1af889f00621efc30a8779153218ac60184911c06297449f404d950e2a1400280010072032c01d86fb0096117c49280831376082c0718a8e8077002c028804b00362a1c027815304f2234454280551b62105c67286fb193239fc03480050c1a000401c80d7008606a435286a3177e30a41948c1900762a240438121067601342f1868f0b42349409384e50d32291402b8547098a0b4470187ed0c560cb43bc807900c9015e3a5834305da2a3a02ac00500bd01460028069000206a45d4404b800a01440258a8502322a3c5448b0f071600040d4809f14f9012e54280c90196012a028c0050085011e034803901ae290c0348a850072035c5df8029151100c63df8a44805305541438aef144d002e0028a8b008e014401881fd00d228f42b18cad00a200c454581b91b622a1420b8d2500163394034800919360a94151826f02b21a3c0fe8a3d0c7e0ff470c897110e62a1c67d8e7f085e380c5478dc706f6281c191850500020a7c49285fd0cfe172472080ff065a00a2028c069150a2a2c0048287150d00c60188a8e808f2a1403480091009010e350800080632a2c0dc800b147a25c44398a8500d2002454380450a8a2a240bf8031033e21bc000826b017a1ccc0658337102a171405584910d2a))) (q (q (ReplayFast.packedGroup 4 0x2c00682d1059a0b14007801715160b440048a90802f2a1c0a48035008a0a1c01680531199003e0058a8b152200140078015150e2a440048a8a802b2a14313861901122cbc10340038006010a009c00300d9002600180088023000c01c400f800630d2003c0030c49001606b8003800a000c5478c50800b2a145458005004a00aa002c047000a1a8400988a3129624b4002800708d61bbc009881b0006008c11280a3161a0a3c54480bb0bae041c10540078006004c02388a3000a2a1c54787d100362a22002cd25195a001c6d8801d002a339416c87e302b2168420b868f151e371c1bd889f0f7e009c0078a39151e2a2c010801900622a2c00289ef12b62a240088467002e00cc00f4011800e00541438003061e29ec0e980108063000c0a48325072e0bea00cca8f00060c3c2aa84910116314a00bc0031522006c0388015050e14dc00980190e5e07c42e28048801f00740038db11b8e227c547837b008e00547208a8719321b9432d80790f56012c54c8653001e30a45438c99000e1b9402380150cb601e400e8db11b8e227c547837b0f5630640908e41002e11a404a8030802f380c04d8a8b006e1bcc0018a8f061e3a3c58689ef151216c42eb800512b62a3c00a8491011600cc00b4037827e00ec02386e5000e2a3c1bd8dc71b62) (ReplayFast.packedGroup 2 0x2f7437a400b86be002a003c001061d00160008555001214d400b800f000a00540b184f705d213bc2f1800705922cb2005ca85000214cc005868280132a1c007800900022a3c0978a88802f003c0008a8f042604bc544400f950a2cda005c00b066600041878050801b2a140478b69005207f4102400b950a)) (q (ReplayFast.packedGroup 1 0x2a3c0048017000200340038011064a00140058a85151e2a2400380110012000400b8003064a001400980cb13de1554383800d0a6a22bc248802f0416) (ReplayFast.packedGroup 0 0x5458a8f00022a240978a851512))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080040000040800010000000000000a4008020000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080040000040800010000000000000a4008020000420000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080040000040800010000000000000a4008020000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 77, 87, 98, 101, 103, 156, 175, 182, 206, 219, 235, 250] 0x4000800080040000040800010000000000000a4008020000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j9.mp hpred)
