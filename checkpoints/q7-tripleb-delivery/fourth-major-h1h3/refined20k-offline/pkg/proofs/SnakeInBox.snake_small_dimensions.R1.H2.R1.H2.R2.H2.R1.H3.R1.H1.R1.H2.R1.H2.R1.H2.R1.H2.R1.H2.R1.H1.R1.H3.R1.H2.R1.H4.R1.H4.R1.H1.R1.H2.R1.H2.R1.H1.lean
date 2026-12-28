import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e434839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4d81b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfadee25c)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe05b924c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x13623445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x123896)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x151872))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105e04406)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xeb5cf252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xb4561234)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x138840)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2022043e861) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x121812)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1005f93f0)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1288a0)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da394668c5)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x115623444)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdb5af24a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844f821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x133836)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023c460881)) (.fork (leaf 0x1b22844c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12c828)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbd5732e4)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x124e42274)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x104a07) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc8589310)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x18620c21803)) (.fork (leaf 0x1422744a81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12f82e)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0x12e25449883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17a2d4568a5)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11361f26a)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c54869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x124898)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f89d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10960b264)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13225c4a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeedd63aa)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb8569236)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1398c2)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0x122894)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4d81f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1035ff260)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc738e3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x118e2a26c)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdd5b3364)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844e821) (leaf 0x15787e))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x10de14426)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x5a034)) (.fork (leaf 0x1b62744d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12d8aa)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc157b2f4)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x128649276)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239462865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc6d8623e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2744d895) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xfbdf03de)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16228448889) (leaf 0x146685286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12781e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x111e1c268)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba13425845) (leaf 0xd5da4246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10760740c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xed5d3254)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb6565234)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x11ee36270)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce31c53867)) (.fork (leaf 0x14622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xce595242)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1025fd260)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe6dc6250)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8c7)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11762726c)) (leaf 0x1ba36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2444788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdc5b1360)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xde1ac33863)) (.fork (leaf 0x1422744c821) (leaf 0x15687c))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x87)) (.fork (leaf 0x13e2744d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf4de2258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbf57723a)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x126645274)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c71867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xca58d240)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xff5f725e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x109151) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c578a7)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x114621440)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd95ab248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4c821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10a60d264)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf0dda256)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba56d236)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122e3e272)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd1d9c336)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x14227c1081f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x131832)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe95cb252)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb255d2b8)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x143856))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdf5b724c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3345688d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1348b8)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x72064)) (.fork (leaf 0x1b62744d81b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf8dea25a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc357f23c)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12a64d276)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3a472865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11f88e)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfb5ef3dc)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224446889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe0dba24c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bd))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11161b268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd4da2246)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x106e06262)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12a8a4)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb5563234)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x11de34270)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c63867)) (.fork (leaf 0x20220430841) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcd593242)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1308b0)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2744c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe65c5250)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be35c678c7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1368bc)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e2444788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdbdb035e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844e899) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10c611266)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x85)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14a864))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf3de0258)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11d80a)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x125643484)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021fc3785f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x120890)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2744a88d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfedf625e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63cc71873)) (.fork (leaf 0x13625c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe35bf37c)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3945a8a5)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x113e2043e)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba15426845)) (.fork (leaf 0x1822844f899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x109e0c264)) (leaf 0x10e1d1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12b8a6)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x121e3c272)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 5 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd159b244)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x129822)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb155b2b4)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1378be)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12689c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15629c51883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10e615428)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf7de825a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11e88c)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x12964b276)) (leaf 0x10d1e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 26 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩,(bitC h 48 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc758730c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12620c09803)) (.fork (leaf 0x17a2744d81d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xfcdf225c)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1a22c448889) (leaf 0x144858))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x14227c4e89b)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13583a)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23a473869)) (.fork (leaf 0x15626c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd65a5348)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4e891) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1328b4)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x10d197) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xee5d5254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11b806)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x11fe38270)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14624c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4d897) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe75c7250)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c678cb)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x117e2826c)) (leaf 0x1f637c6d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10e1ed)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdcdb2362)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e891) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x105169) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x4f01e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf5de4258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc05792f0)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13b846)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x2022043f871) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca15426845) (leaf 0xcb58f240)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe45c1380)) (leaf 0x37c3f8600bf1742d84f03e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1622bc568ab)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x114e22442)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12581a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f891) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10ae0e264)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023fc60881)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf1ddc256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbc5712e0)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13a844)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 14 7 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1922a444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd2d9e33a)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x15a29416825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x105603262)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea5cd252)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xb355f2bc)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11be3026e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4768e9)) (.fork (leaf 0x14224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xdfdb824c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x110619268)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12e82c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xc3d802fe)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13c8c8)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfb5ef25c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023c4688b1)) (.fork (leaf 0x14224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe05b9370)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110e1a432)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd45a1246)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x106605262)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12a824)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb4d62234)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1388c0)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c638a7)) (.fork (leaf 0x2022043c861) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x121892)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x420740c815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x130830)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14585a))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe5dc4250)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13683c)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x142854))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdbdb024a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f821) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x5)) (.fork (leaf 0x1b22e44c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c8a8)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xbdd742e6)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x125643274)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x120810)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfe5f525e)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13625449883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe35bf24e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da394568a5)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x113e2026a)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd7da8248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e821) (leaf 0x153876))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10960b414)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1422644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12b826)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb8d6a236)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12163b272)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17e2844f897) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1035ff3fc)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e195) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe7dc838e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb0d5a2b2)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13783e)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de39c678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12681c)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e821) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10e615266)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x5b036)) (.fork (leaf 0x1b62744d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf75e725a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11e80c)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x128e4a276)) (leaf 0x3c43a8730e41c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 4 (by decide))⟩,(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc758723e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x11620c05803)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xfc5f13e0)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63d479873)) (.fork (leaf 0x1a228448889) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12789e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee35c5b897)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x111e1c436)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19623c45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e899) (leaf 0x152874))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x132834)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xeddd4254)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb6d66234)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x11f637270)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x18622c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xced96242)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1025fd3f8)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe6dc638a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1a233c668cb)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11762744c)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x15e27c4888f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdcdb224a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844e891) (leaf 0x1568fc))) (.fork (.fork (leaf 0x104169) (leaf 0x10d613266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x4e01c)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf55e3258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbfd782ee)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x126e46274)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2022043f879) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcad8e240)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744681d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xff5f73ec)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe45c124e)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x114e2226a)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd9dac248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xde19c27847)) (.fork (leaf 0x1822844f891) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10a60d418)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf15db256)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12363f272)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd259d338)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xda19416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1318b2)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb2d5e2ba)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x10416f) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4778d1)) (.fork (leaf 0x12223c46889) (leaf 0x144681286))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdf5b736c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x73066)) (.fork (leaf 0x1b627c4d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf95eb25a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc357f2fc)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13c848)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc658523e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xfbdf025c)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1a224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe0dba372)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e23a473869)) (.fork (leaf 0x13623c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xd55a3246)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x107607262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xecdd2254)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb5d64234)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11e635270)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce38c63867)) (.fork (leaf 0x12622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x13a2540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x101dfc260)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xe65c5388)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678c7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x116e2626c)) (leaf 0x1f63746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2444788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xdc5b124a)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xea1cc32863)) (.fork (leaf 0x1c22844e899) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7)) (.fork (leaf 0x13e2744d893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf45e1258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x11d88a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x125e44274)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021fc3783f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc9d8c240)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x15222414809)) (.fork (leaf 0x13a2544681d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfedf63ea)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe3dc024e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17e2dc578a7)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11462126a)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2744688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd8daa248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda19426845)) (.fork (leaf 0x1c22844f899) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x109e0c416)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf05d9256)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12263d272)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd1d9c244)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1422741081d)) (.fork (leaf 0x13e26c4b81f) (leaf 0x150870))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x103e003fe)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1298a2)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb1d5c2b6)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11a62d26e)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xdedb624c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c629c51883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x134838)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x6a054)) (.fork (leaf 0x1762744d81b) (leaf 0x14b866))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf85e925a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc2d7e23c)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x129e4c276)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc7d8830e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2844e895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1f636c5d89b)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1358ba)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x1962ac45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x124818)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822844f89d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x108e0a264)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x115197) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee5d53a8)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb7d68236)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x139842)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x18624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122814)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2844f89b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe75c738c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728e3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x11862926c)) (leaf 0x1f636c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23bc738af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdd5b324a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023e440879)) (.fork (leaf 0x14227448821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x5602c)) (.fork (leaf 0x13e2744d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12d82a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc0d7a2f2)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13b8c6)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de3a473867)) (.fork (leaf 0x2022043f861) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcbd9031e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xda1341680d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf83ee)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x128820)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba354668c5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11562326a)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12589a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c48821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10ae0e41a)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023e460881)) (.fork (leaf 0x1722844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf25dd256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13a8c4)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c728a9)) (.fork (leaf 0x11e23445883) (leaf 0x140850))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x123816)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x105e04262)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeadce252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x11a804)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x11c63126e)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023c4768d1)) (.fork (leaf 0x16224447889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdfdb836e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12e8ac)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xc4581300)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x12be50278)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1c0bd42f1847e0bc219cc775028a1dea19ac8f3117e1922199c1850afe15e2198c66306550cb633d868112110cae39f873902fd0c7e47a815a862f149447543138f921f34484431187ee232447943078f0a0c1a185c7bb0f662422184c2d10ed20c1e3c4817e8603180c47d82f7075e0e12178c23d02ed0ba607080e302f506c647981b1127e06b2170c12d0c8e01d41fd81a685a323dc3b2814b0ed10b1e1f28628857f23ac1698069017d0aee2cc88f307ea23ea15cc8eb05a601b405f42b1853a0a6c0bb42af85060a240bd42ad9af23622106c20d17b50aae1068bd8854f08345eb42a3841a2f52150c20d17a507460e88aec853f0744575428183a22ba213fc1d115cd09f60e88ae483bb077456f427b83ba2b7213cc1dd15b509de0ee8ad884eb077456b41e583ca2b02139c1e5157d09b60f28abc84d3079455d426583ca2ae2131c00b156109860ff8a5884a307fc52b424b83fe2952124c1ff14a5090e04f8a3683ef07dc513424183ee28920fdc1fb1431080e0fd8a1683af282410181d713f508ee10189f6846b23a4265423391ca12c208ec8e30239088611086c711f108c645084ab0c6508be11c8384845b18244bf86068457182c2c285de8453001c33d86670d4d085e2ad855d121108365e7800117a1082e561858d158908260348062840f23bc2f085df0e360954230803511d505ae0b585e08047095c011825e840323bc2ef89750bb907f65178a3103eb12b447841e5956a061455b41dd95a62b54096c5a111e604b447d41d5958624f456241d395e2053e0a785bf11dd0746570818f15c5028627b80a111e9034e5508a9f14e624dc53a40cd95120334545400b80162a6c5448a8b039a002c0f181ff1536034c5248a5914d6002c0ff809f1536034c54e8a81150629cc53a8a6714ae081c52341cd94ba24d452f40d395162a2451f892b1481002e10480d303fe296c0f18a4d03fa28f40fb8a2d03a607440ea81dd03ca07340058d871b0a26f2005c00b139507360e689d883cb07944f141dd83ba27c20eac1d5140107460e88a1083a707d450f40d383fe078c04f81f703f629bc5388a5d14be29645248a4b147e290451c8a271432034c0eb81d313f227ec4fa89e90152279a069ca09140628140698200841307fc0f1809f150a2a1c5398a75040a29ac52c8a4b040f28dc51789271461081653a8a7314ba24c452f4203840627940c089e68407074c4f442018a6a23b20ffca4f031a29420f1c09f03fa28ea04fc1ff0402078c0eb81d31416283450289f913f627d44f4809f13cd08060fd8a1a83ff07dc51441fd83fa07ec0fa8a1c83fb07dc51541fb9426000c50a41f79442060c51141f583a2078c50741d183aa07444ff41d583ba07544f741dd83ca07744f041e583ca07d46c28d83137507d600589c883cb07344eb41e383a2075c4fe41d183aa07444f641d583ba07544ef41dd83ba078c6c18d811371078e00589c683bb07344ea41d783a2074c4f541d183aa07444ee41d583aa075c6c08d7f136d075e00589c483ab07344e941d383a2276c0e981d51afa35ec4d941d5801627020e9c1cd139d07460e881d31afe35f44da41d38016270a0e8c9d1039b239c4e6400b91c626fa004c00912e6002a0e5c00912e2002a0e4c00912de002a0e0c00912da002a0cbc00912c6002a003c00912a6002a002c0051232001a0c7c005122e001a0c6c005122a001a001c0051226001a000c0011222000a0c2c001121e000a0c1c001121a000a0c0c0011216000a0bfc8e911ca24120bdc8e711c6240a0bcc8e511d224020bbc8e311ce23fa0bac00b11c200220b9c8cd001505c6465800a82df21fc005416d90fa002a0b4c87b0015059e3ed800a82bf1bbc00341598dda001a0aac6eb000d0546374800682971b9c00341498dca001a0a3c6e3000d0516370800682831b7c003413f8dba001a09ec6ab000504ee2db8006827316d400341378b66001a09ac5b1000d04ce2d78006826316ac003412f8b52001a094c5a7000d049e2d28006823f15dc001411b89c6001a08bc4e1000d045626f800682271374003411189b6001a087c4d9000d043626b800682171354003410989a6001a083c4d1000d03d624a800281e7124c00140ef8922000a076c48d000d036e245800681af122400340d5890e001a068c485000d032624180068177120400340b188fe001a056c47b000d02ae222800281531104001409f887e000a04dc007087a0012045c00708760012044c00708720012043c007086e0012042c007086a0012041c00708660012040c0030862000203fc003085a000203ec0030852000203dc009084a002a03cc0090842002a037c4010011019e1df800880c30b84004405f846a001202ec2330009016e118800480b308bc0024055845a0012029c22b000901461068000809f0824000404d840e0002025c2010001012609f8004808f04ec002404582660012021c089000901060438004807b020c002403b8102001201cc07d000900c603d8004805b01e4002402b80c20002014c05d0001009e02c8000804b014c0024023809e0012010c04d0009007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x8d603b823489c3000410744df8ed223da247c003091d13760cb87de862b0c5447c42b5856a23da171c19705c50af615e88f689b7063c2dc44d98306018a05ec0bd11d502fe05f88ea8183030447540c5818a23aa26bc31d11f10c6618c88f886830d0447d433f867e23ea19ec33d11f5015e001805689ab06142bc41ab835623ca0d6c1ad11e506a60d488f2835f06bc4794385870a23f2269c81511f113462ee88ee8997177c47744c98bb223ba263c81711f112e631488f0896f203447c41cf839e23d2258c54311d9125e0c184968933151c47644198a7a23b21a9c54511d90d3629f88ec84db15044764009801210620fdc34d06a6241a0e6c26d039a2aa45558aa1153e034c24c81cd1552034c54f8aa11556154c4768a8b151e29e40fd8a5d0142297a24cc8eb01d223b45448a8f14f207ec125ca5d0a02297a0e6c49904962a2c54481cd04962a2425b8499096207ec53d8a61049211f40e98241040611e411d89f3123a27d225bc24b151212644758a7514f212c40fd41cd94e629e40e681fa8963297404a8a5e87ef32341fb8c8e895f23c425588a10b1a18a2228cb230c262c921b0c36111f10bbe177817688130024204841881b30364476418183021bdc23a8450895b1e7c3d1890888f311e4503424b84962a4a1d2c3a51aa1129e1d28d4e8933092c54a41d383a628ca23ec47d1485125661f828b1881124e5bb865f16f11246646878b191d123603a87cf11d9122e002817a875f2ed40ea8bb286772e145c38b7716f22dac4a88b6284c730fc3a08c40848723ac05f892d0179086e1d788fa840b097c48d825a83ff087447b41fd91e606bc0d3833f0072107a0fcc89b113224220f9c7870f0624220f2c8f904360d1c18c41e3895612bc063c8eb018e246c06141dd91e6131419a41d58d2223d40f981f911e61a5c476419b833a066c0bb41d185921e2c47b40cd91f20bac1c7831481970cec47d40a38302114204fc8f1113e160c314400b83aa122c0e881dd03ee2b440f2824303fa002c04f81e303fe2ac454f8ab314ba08140658a5f14ba2a8454f8a2f1462028c28388ea819728dc52580cd14be29745508a9f147e2904065852d11d9033652c8a4714ae29b454080cd152d07f60fe8a6704c6034c53e424384c6034c1218a811532002c559448b82a62bea0eacb0f161a122c57e81d515fd122e0fb8acd04f60a7c139c15315f107de139848b04962a640fb82431505122e557824b15262a245458aad154224e454f424b83ee29fc53e820503f7075c53141f783ae07f453441d78496122c24681f703f611e40eb448d83a628d2245c47d148911e650184791409001e5e08007178512265fd800517f9121e60487011815121666187d119810e861d0848511f2348c4348d24874323bc69183a11a49121669183931a490e961d28d4d084e352a1d2c3a511f109866b481cb1ad509466b880091ae5090e0fe8a6d04c211f40f18a4883fb09440fe81d3048507f623e8a4683a728bc4788a3103fa0d54475415382a6074c47a85c115e1054e4778af102a623f2241cbed0db62fba0d3c1a711e51206478889f08ff162c314447d947e01dc520447b953e2a842b7856902fd11ce61c8c4d189e30fc6208c3312c230aa234c17f031a05ea233c6c30ed9118e22d85e088af23e40a3813f1019113e3a18444889b23c42c588f1113e1a0c317444b894a18ca224c62f11e1111e2c5862e888b1d240bf444391f205640a48810888304b403b8645034d10fe47888a10c5510f668483511a1510ee301812901da05fa21cc8f91026268c40a443791da043408b853e886b10c433283748867189c47841298bfe04a430144318cd219b4195442f852a0a3c0bd442d8d2616642ff442b96ee2de433888f0845f23f41d5822e8853176c477414f829e170447a4427915623c2212c8ed0a820424211c54d02fd014e029817a88430e2c1ca8906883f0d1c1a4817a860b025c04c817686070c141818176821323b42a081090a790abe1578258883b1d9447b441b87c60bac1ec4417901e23e21b2c77f06ca1dd220ac7a10f4a05fa1c9c39311f9104647983d7079e069a201cb7703762de2200c6f902f10e966a58d4d074a228c47b43ff8c0e25ec30243f78f361e540bf43f396522cfa1f2c77f13121de21edc76d11ed0f563bf898b0ef90f4e2c08578879b34dc0e08d3887831f041e04365821a0d921e5c6f50f61037606e88ec878f05fc35f876c80ef01dc26388ec878b318463a413d827a05e21e1cccd032e333a1dfcd57077d0f0627686f50f610e461c88d60877f0e446af43bd89da148a1ddc8ef0bce17c42f043b98a8625ec2a243b589ce125a1d9c6cd0ef90ec6306861112110e9e684834b1a150e966a583eb1a990e7e39a897f0e650e763cb89088723356c0e48d5c87030e04476438991e622fc32443878c22182c1b4833902fd0e0e4798335117e0ce4327812f02fd0e0629e898d0a7d0dfe278852086fb0454099817e86f717fc4ce860086eb1cec39e890886e70d14483436d822e05fa1b5c8ef0bb226742eb4369916222e448443678da61caa18dc31912b20c6a1b2c15f02fd06ce5bb81b316f10d8e39689ab0e550d86362889d101d0c2618488f686bf13c424b407780ee1324479435d82fe0cac366873286ab01b425788f6869f23e418a831d008e)) (q (ReplayFast.packedGroup 6 0x1dfc0aa87348bfb17f4183877a8c030cac0bf86cd0e6917f64c584bd0bb9034626480d1099517ee0e8817a8bf30d0c48345f58d9a0e7a2f9c65b02fd17c62dd85bd02f117be5aa8b6a8bc7057c3be44b191da13143bd833906da12c22f0c5850971177e366817e8bb723b43ea85da8bbb0c1c0bf86cd0efd176e47684c508ee1062287c8f30b26196428744998932262413643c791ee0c2418384a9078d176626084968a9b23ac3e2845f0bad0df62a6837c8baf23ac255867f09d1175647e81568ba723d40ec81e9039d17460bf8159029212da1f5c8ad07d623da2d9c8f7095216ca2e6c4b9022211222e5c74f0e9624222e4c8f9072e23bc2c5886909a5087e110821f11ed1116222866b0cde1722222c6670cde19c43358445121117263a6817e8b8b010401e80c48b8705c448441058d8612da081c1050206241a2e0c6b50d9213d22dfc8710c22180a21dc72b0e5e050421d45b98b9e174c20b45b788b2028a2dac8f7094622a42d9c8f70d8a16a20a8c4d302a2105a119c5890a0d01b647b806d04650bbe47b84a90a12046c26f406d80da07d60fa88ea85db0bb417745b18426138217ac2f50b5f0f8c1ec44278e221c5c20b43eb884e0fac47c45ad8fd21fac0bc45ab8fd21b4c27a42d58f7e0b5447b45a991ee1ee420e45a7871e23f4172822e8b4b01ac061454799d233ea151ccdd19720a8a2a2cc931949150e1d78c828a8331a4641453f98d231f229ecc4518b114ee0038c2e8a6b306c6174483983630d2150c2a1090514ce5be8b928a532df45cc452784fa2d9a267cb5116cd12ce5a88b6c84eb09d459f415382a62c6a244cb031635121e0a98b1488d32c0c58a43fd879a151c65343cd879a151464a43cd875e150c63f43af875e150463543af84ee14fc62d4277848212246234241800e121c6184007875e090413b800717c90ebe1d78c1c84830f34120853d17550f361da853b17290ed61c3853516fd0e1e13e853316d109f613e852916a50a56306860f070d09f613a8527168109d6104827d165508260a98275162d00460c18011056208220a9c26502a62c12031c183012e01a40c98062851f0a543a38751051e11a21d2c49f030613041da42df8fb2133a156c8db09650a6646d886c84f70b7c14c412187fa04820ebc1d704f5080e0eb8a8f04060f34553426583ae09941568a9087430e841d24485890a0e922a8c3a10aa1168e24285508b43341468b459f9a0e34522cecd051a29166e6718cf48b2f338c679459599620aaa2c7cc89194115f66458c9e8af3322464f457798c231da2bacc3b18a115ce61e8c508ae330f4629456f8502309a106cb9f041915b65d0820c8ad32dd45c4456796ea2e2a2b2cb4716b915765a48b5e8017002c59b429f80162cd213dca8f04c9075e13d81d714c909ee5308a7a84a3358c12842739ac6359a0e6c1cd163d08ee0e68b1c801707340058b2083ef08ec58341cd8aba09cc14f827b039a07dc567455d84762c2a2adc23b161109466b28250872335641c843a59a920e922a8cd470749129e6a284a68a9f350c25343a19a420e82242cd1f074111f668e847c88f3346c23c42ab997e0aaa153ccbd054d0f0e65d83c3090a331a1e1c3c319a5151e648854598f6150e633854198ae14fe6218489985a121e1d78c1885032fac140427f97d209fa13ccbe704f1120e5f18276875f001c1d7848717c2120c5f8448789122ffa1d7c487181908365d8820c84d32ebc1344249975a0922150cba90481001e29e82a1000e2e9c1d78bb6800f001c5e2453d972214ee5bd853596ca14ce5a78529967a149e593827d962609d60a98b0084cb2a941014153879a054c13e8275158e2a8c132415382a62bca1e6ca8d055b298453b41d393ea074a130c9f303a50946156825104c235ba128c2511aed0ab615683cd04c235b21e6c2511ae90e861e68d35074234aa1e6c3cd1a7d11f623e8d33074234a223ec3cd1a7911e623c8d310742349a23cc3cd1a750aae155848519950aae1e18cd6854f0a9c2428cc8854f0f0c66a42a38546121466242a387863342140c2810546120c5fc42a38912301a140c487182909fe13f828109062fda140c489180909fe2438c1284f309e413f848317e909fe2448c0284f3121c608427784ee09e42418bf284f312246004277890e303a106c20d04ee0ebc5df4277800e2f32134c2ab04d20ebc5de4269800e2f2a124c2a704920ebc5dd4249800e2f22120c2a304820ebc5dc4241800e2f1a11dc23b0502073456582788477054c57b4203840609fc13b82691591080e0a98af483a7092423e81d30482080c11d84788a4b163c478446188c200d447542fd85fa23ea291cd2d043634ba290c7eb0b061352107ccb7196a083c65a82d5196d083e3df88f680a7000412f802300a6083a28fc8f502990c7647b879d08cd07fe44f88f9114a22840ff831c88c723bc30784628a3b060c047807500c50f4e0c283d286bf060c1af422b845623ba28ac1d50d39144e4788631130a18ba18dc31b11f102360c6808c866f0cdc47d450f8ca223ca286c64d11e5142631688f08a0f18ac47844f98c9e23ca27bc5e111dd0ade15b88f689eb000435841c183822212277c81111f113ae0e488ce8827001437841cb8396104a061c0c311d513a629088ea89cf147c47544e58ed623da271c76711ed) (q (ReplayFast.packedGroup 6 0x13d23edcc41052230fa3eccc3f12c231022a2c54505451c1e3838c1688031bec20047d78fa611dc397440d881a236447a450d91da1f4c20c44f989f2265c28643eb87d623c23e8c4f1093e1aca07fc5f901f203fc20f405b80b605ea3e6c8f316c2124c3e4cb6b17011cf64758a750e791b2645086c885b7100c0d98906811b0ba40464287850e0b6a02ac33700aa0cfa188cd550622354a19ac8f309860cd2359c4c3092d08de14d8213046e1aca0fdc0e501ce07ec174433b970e0cec5b08b6a8f8f23c445084a908650ee61dc88ec8f8311d42de8455014516361ab8906830316f40c0425b96ee19ac5bc411984b6255412c409182321634477408f811e02440bb4421859e241a171c76719dd0b6e1c584210ede0b3c16d82e2875b23ec1d6833e8f5b0d6447d45058a0a140c0bc47a381ae0e7a263c19712110d5626388f883eb0d540fa47a18dbe000c0bd44c789de264c26342af805e08e4157479f914212e23cec12f0c091e1e47981af125206aa3bbc8eb005e0b4c06246d785a61dda292c8f902f216b436b41198232149447c4095812a14044764781985631246258263182e14d234ec4fb0bb100ee05f803b0181062e345869c83132c8c5928189031605ea211c54b08451dde10e838f04ad1dce10c825e84db11dc136476f81ca039c483476d91de0e3c47c858b10d2132239ec0d304ca1b64544425584aa257412e4595831e05fa110c8f711420882291c8710e7a194a242c8d511e909861308484841f083c2ca42a38a46083c151447984c211e21e1c20f0785156e105855a8543185c15040078416185c0e98007186909e630b8278876b082c0e983b5173109fe30b827e8adf185c2b7423b841608ea0fbc20b03ed054e0e9820b02a5073610581cc875f074c30b820b075e31f2120c20b0c2e074c120453b83a6082c30b853a8a4f082c0e98526870f082c0e9838684ef074c105861704ee3162243c1d30416121a3b5c1d304160ed45c942758416074c13a42098416074c10442658416074c13240d38416074c069427d8416074c13e8b6c8acb002c2b2455d801615722a1c20b0c2e074c2a145a384c2168a1d0c26107411546130855088fb098423e459b8a46166a2cbc5230b2d0a9e10782a68557083c65982aa8ed3148c66f47678a4633823b2c2e511f51d8e0a788ef029a23f220ec8f702f21adc20e476182b605740bb4759928e0e123aac33b16962d52212c8ed010e11ac212473b91de118c22d860f0e7519ae337866b02fd1d4e271899f09bd1d0647784f70e77264c214471f987e0a3c62046c98f7a1b2238dc289005e09721aac35511e11c3625e87788e1323c4254866d0865154e5508553153d1c166898cf919f910fe44e843f07b61b0c0bf46f991de115433f84c88def342436f8d0a8de323d40f78093039d1bbe0e9820b041211441f946ed85aa1ec2143c285050e241a232c46508a6028a22bc8ef09a2183c22b817e8dd30d6c47d429f91f2227435d84168017082c14f86ed16221bac374800a8ddb08ec00546eb830e2bf2291c8fd19b20bf466d420b9586148c5618ac50dd6082c47846eb823223ba291c8f90a4a2b12130c52311f9074e37581d308c20982375c8ef04c200dc0e946e983ee073225fc4fb097e125a373c031005a030a238c4fd08e216da372c45115fd1b8e1d583368dc3078431b84b88dbf217c42e817e8dbb13f423880a28db32a840748a9e8daf1ae420b46d581e602a40bc46d189f613f40bc44578d9e115c1b284b68d9f052c09f877e81af05540a0877e816302c406b834c8bc7051c2f1422191ee0884364c4ab08391b1e0aa814909c51b062c48981046511b6476817f08da1092119c8f10cb208ca2c4c8f10cb2162422446bf91de219c2c5836a8d7b0e4c47c4133897204cc28445e191e219fc2f046b3844e1382358c05f059a05ea273c0db01aa139a1c0c8ed098a0e022aac5570aaa2422321c1070c851abe47a814c8d5b23f40a646ab8c16164c11646a9825a08b2353c21b0e5d1a961fa83d880c701d4031461d91de182c2c2822b12f213da038c0710c391a8e08381d7021604541a646a18c1605fa34ec60d0c051a6e03b81a68d2f22fc2628774821f23c43358630820f043c083834c8d2b33f4686465791e2196c25481d6840723c433d86570a25075e478850713221422069c1d701a6080a31bc1db0c6e23c2348cc1f1865186e591861b16491a3e2c282318cfe08c2346cd0910be342a010c0c3004202fa0c3cb23030e2c92344c5f909ad1a1626e89088cfb23ec065895b067d19e63c484bb0ef519de6758cfc887f23c447b8111095210fa339c27304a110565a68b548237323420a8c8e8223046c08884de8cc71c9c43881f30efd19860c8819302ed0236039808c8ca71cbc4d287308ca311b4397414391ea050a327c97f06b9193647886590c61192e6328c6c8bf30d142fc410d8efe04343ba464996ee19ac5bc457b83be076448344d58af61352312c6570c49191e23b88ec8c8710dc26f46398c1618240a746378b1623ba319c1db11de078422388f08c6323c40f081db08921614477462f95422a7c07d810102f518b626a8178826b04d4224462b82fe0c1c36687808c4f053c47746258cba2422311cc851935187603284d88c2f2f7410f8bde8c2b0eac1c240ad819202b41a646078d9a) (ReplayFast.packedGroup 6 0x23b423b8419021213042f880790dfe119444888950bba18e42c38131087101e62f881d502f216b42c081510d4208b42e7812d04360cda007c00100a2013414d8825106a23f41eb83d111ee14040078399071e23e444e8079071e0e641e783d707a203d4054812d066e0dba03cc079079e04b419b836e80f302a428180f309f623d437088ed039e1bc40ea8388801f23ec46a800f059e01ec03c88fd07a2014402783850752086c41285590a020004026804b053620d43e583cf07920f5c47b8061039e058c0ea88ed08ee1b44276818b0252180c2df837b085a04b408f80cb02d6183c476807b00f223dc44e883103ea041c06386a10dbe03fc037416b91f203fc06380c1005e0d3c373816a815323e405485bb0a4223c2054c5010f961414368817911ea23b423a85bd01521b040e786f103aa23cc3048639117e06ee30785fc82d700f40d5406f8d860d52030c8fd07a2147c47a82cf032e01440278559070a012c14d883511ee079c0de88f11142018447b88f11142079c3e583c90c1a182c3078611060e01bc47b830703ce1f2c31b859b087e17743dd836880df033426b80910652173435085dd0d9a22fc037877c80c3059431b86e1100e1d0410381f5006a01840624165809e012c41a88fd079223e4066809109ee132c0b58979103101be03b8410801f0f44028804f070a23f41d183a90c2a086c41285590a020004026804b053620d43e583cf07ae23dc007889d11aa23d428f816511ea23dc44e85010f96209c03f812d0b2223cc06581bb11e623d43c386f100de15ea0ddc8ed08ee062c09081cf03aa173c2df860f10620c1c083843b0d421ea423341658da223b40b181e70c6e1b842cd88f109461b540bc86bf09ee11d437f82050d421d1c3294163839e1bc40ea88f3117e1aac2fe816188de183c301412191e606f42bd8633037606ba007c3d100a2013c1c288fd07460ea410d88250ab2000402583c907ae05841e4804b00a2135c47c834507a2013c1c288fd07460ea410d88250ab214041eb800105b217e409083d100a2013c1c283c90096135c47e882d019a0ea441285590a02000414d883511ee141427f88ed03f623c40b288a10cea15fc007412191ea174c2bd88f3039e07ac09088ec82c3235426b88f9068a140447a857b039e1a240f581e911da23cc090c477085a1b42007c013001e12e408e81e30242070c0b18160906b23f4477814d11aa23d2419c00502fd1e863d687a0906323dc18387cf113a0c2427187bb0f661b0c1b4867902fd20be37086f111d9114e477860f08a61d02022c8f303de06b402281a68f071e0c26e482d91f203341c78047808e135a415c1af00721042371c6e311f520a630584d080ff01f403f85bb0b02166431648278fd60f4a412c5d511aa23d2411c7cb07950366048867b0c1a05aa039c07301b1208609681ae8d2b0e8462e839118da19cc64083bf192e129c3f2847919d61a5240fc5850cb2182c26d442185b210823b3cba503ce2e8a0e6c767039a207458c41cd839a2cc240ecb23164a252c588481b91e2227c25c462d8b5a18b22acc7630b8e23d202fc5590abe05fa02cc05f00b20af2111c22309c120661c7821504ad202636d82270e55185617b86148f7f23e427789a109a51da647888a103ad191e47888a10cfe20222e7c1d503de191c30145c391ee1efc26f439d8f1e0e722b4c8ef0c16161c265438191da1f541c045678ad2159c5bb8b7916de2d8c4a88b60882f23e444f84168b3723c444f85cc8b2f0654378435391da2a2412580d281b7036c05d8352820b23e4308860d0b9e182c185817f10ae04120b6c8f90b06227c44b841709de05b42e1443f887e23da0fec1fd11f5083e107859a85570aac2cd42798556165a124c24904f108ee11d8b308ecf0734599459b8ece166a1fec76719e10f0e1e18c9319550a06151861703a6082c1fe427f84fe185c1408c288d0f09fc612468384fe308a1e1c3c30ed10a9e65782a682d711840b543fb91920fec4794501812a140447641e78d0623c434381e711d51a0e477868311e1174647888f911de162c43485cd0996112407681370ba1023600e808c902f23ac071808f01890bbe17788f08edb128c34e4471872e1db20f0c5bd08e1076e0ed81e10c6e132a212c08508491d9647e88790eca0e123acc14d11f91b060ed81e10c6e13222e4c6c111e10bfe1c785c880230034008423785fe08da2cac747085e1d442ca418188b206022c6cd091a1610f42c647538ea623da2d3c75911f912862d388fc8913156c244435f8942130c1af45a58b4a23aa40ac40f11f91a9635288f285f70be417d81769027027426c4811917e06c447d480f9142225a406c30309c120262bf84b8900f23c4255867f0901201665682a68bff11dc2ff47ff88c2115406247f1917e1dea3f7c45f08c2095a3f6c60f0c091a960f781b08d1323e40e5868889ab164426a45af832a1a9217ac0c5125e02f2179c5af05ea0bcc0bb40a189461aca04ac095014223aa3efc20f0b2d0b3660b8c1e84131f6c3ef8906830f082413a83f3030e2c4206ec2cd092223da06cc8ed01b2248406e47e7992e1f963b48ca907851f8e42a8d0a8d43183c35047e1827205fa166cc8d059a323a075c01d00362a8454f862f01d623ac2a988ec8e0b1c1423e47df987e0a4c62047dd8d76)))) (q (q (ReplayFast.packedGroup 6 0x4ec09a44678cbe06e4479446191ee1ef426f445791e62d8c5b78754887f343464082cf99fa325c16744398f4e0f6a217c2e31a01105637e86ff02f1104601b825687af0c2c1ed40cd91f2087406643d38a6a0f46299829a879f23e410e83ce806f118401b88ee81571ec405584e8879f0f8c26b43c9843a097a1e0c4f30dfe1f021cbc53f0a890e265bb81b516f10dce5508a9f0ac61584484426589ea05e2125c09504ca1cf204aca5d14be092c04a88ec813f2d5c5b5809e86a71a0c61b426584ca034c2a98a8a83c31bec0f0434f91fa0e3c17585a6851f0a3c1cf4335843e08741504329987e10bc620431184922e045cb42fd987e165462042cf8fca33aa150c6c911ed09263b3824885031d9c140429b8ece0a82134c76704d10a5e3b3856c841b1d9c10642418ece090213dc7670a7509de3b3827684df0eac35341fb91e212ac32341eb8fa610ea0e1c3e1039506ee3e983c08303228444b416b970a0cec249841482cb000c20f41638f5a1ba40bd412385fa23f2090c46f0fd9047633588f081eb0e641c7843881e723f40a640d99646187c59240a98c9223c2050cc3f0ea2310204fcb831696133a048c399071e12da03dc6e90f4101be06887e10995019e2ed869311d9018637f84750e55014623787510e59013e27b89790995013604888f0801f0a6c0008835009a2354007404d91e223dc47587bd114212ac33f84df009a13c427981790afe18a2026c78911d619fc25588a10f7a1f2c2eb889108b617742c286288097183c116400f8ece0f5c59c882500020144027804b053631e441a845116220f4447a804d11f21ab457e81f716322cb45a1806106a611a41f98b57169612cc4788ca319ce23dc2488c5518c6003c0378c17171e08ec5a2855d16b6159c106856f16e20cec5cd82690d0623f41c78385040a09bc6158c370ae20f142bc87df11da11dc54483c9105a135c02e862f0ab21d9452f8d1906221db4033867f0d0229d41c38b83172e092460f8c3308e6317c6388c8519362014171807b0ece2d2c2288b11085a23ec67c8b63074e34043b5859d1a220a8423e87810d2901ee0bc809f0151019e00988f100c223b414d88f70eda013c1e888f500a2013447c86ad00960f2447e882d019a024408e812304f62284007806f071e081426b805d070a09bc0338559000220d43e585130b9a01ec3d88891112a1bfc0bc8333025e0a3c2ee80030c1e0a5c1678164813f1bfc079874f0fad018614d88f707a20f5c41287cb00a2013c025883511fa013447c838f0ab21d9404f88f50792077c0ec8093070a003c037820500ce135c47d83a900c20dca03dc04f11fa23e41c7855900960f24066829b106a1f2c47b82d50f761ecc12b816501b2182c307861106d2177203cc8f1094612e2026c29b11ee003c037804f00960f5c1e8889d00f60814026807911e1013647a829b11ee0f441eb88250f960004028804f106a23f403d838504361564026809302c623c431b81e7113a019c13780a111ea0a6c47b83d107ae20943e5800100a2013c41a88fd00f60e1410d8559009a024c0b1814d01ea23ec47e83d100a2013c03d8385075204b447a829b11ee0f5c41287cb106a086c2ac809302c622741e7859900c2048207ac63703ce22743e581791122114c31985cd025e1772050c52102f2224423a86ff0b9a181430386a0813f23d4049816280f323d405084a30eda20bc479406f8f72208a026c8fd07a201440278385043620942ac829b11ee22740078001009a20d43e583cf07ae23b423b818b00f2218443280f3015210b4479806f0f96027a037c7eb01ea0f4c307812d0bca032c08486df00de05fa03cc82511da11dc47e83d100a2013c1c2821b029a15640078001009a0a6c41a87cb00f205ac2c3860b09a2181401a859102f2060437f86ed103105ae3e588f7013e02a203cc82511da11dc47e83d100a2013c1c2821b029a156414d88f7001e000402688350f960f3c1eb80790b0e182c3028131112a10e203cc0a9085a23cc03c858111da227444888270cf2115c2ee844101920ee2082c6790bb903d623b87cb0c0618142e78699088207cc448877a81e711dc0c587cb0c1604a430281d50d261a64096841103e601dc448877a813f11dc21688f3079e0f5c44888270cf2177409688fb0006183c06585cf1056107a03dc8f5001e0004028804d0536209441a88fd079e0f5c1e888f707320e3c1cb807b012603cc41288f500020144026829b07a20f5c1e788fd106a003c1cc838f072e01ec04988ed08ee23dc44e87cb098210641dc86990d160dbc1a0809f01ea162c47840f5912a134a079c5f111da0e3c1cc889d079e03cc1e7836f066e04b429088f081e702a444a858709a6217c1b7834081531f2c0bc88910dfe19e423285dc813f215442f885b013e234410b409f89821f2c47b830710621df424e85de80f723dc44e88f500f601e40e7876311e2079c31b81db0d820344115809f09461b8204fc8f7060e227404f87cb0dfe1ec446985cd0209027e0bc85ad013e16e43ae843e80f71f2c47988bf00f60754054812d0b32164c19b85fd043611bc307860311e216f40508178815323cc45f8335015211d42de863903761822054c1790b5a16ec1e9407b917e227447a81cf0ec623c40f3863701a2173411585dc80f322743e581d503de) (ReplayFast.packedGroup 6 0x23e42c5889f02a1203644f889682ef20340bb419980d2066242fc58b113e134a31fc63f08910f261c783c8828b05140aa872c90ab236447a483d8e02187a35ec83d11e1153643486bc883b23c447b88a111d6153425581fb09e613c420e45c7829a171c47a473d962223bc57e84510e7921461d183a90edd213e6478c8d0cf61a041d7c7910f3224220e9c3af0a8a074c426c49118c90306475802f01c60302425c09f0dcd21263e583d486cf1f2c1b3484799321f92047c8eb04260864047817b05d21dda3cfc79f11e1105e2c5841687af07cc1eb44678b9a04d40bf407991e222a403c85ac811b119c046484591d60b4c01d416b96aa115c5b8816a8c8f23c433f8646862f23ac25587bd062d16de0bc86d10b6d0b0610e82c0813f092c2ad8b190ece2d5c13e809f11e109261c3824890872d8c2ae484191da2a2c36c84868d6f1f3c35b418983121144477450791e2227c283482f83f220ba41fc45d0e81011e02383148bc70ce427f452f878a15e2296caa100be14bc29685e2907b128c23f483b9542158454f48398c1e134241bc39907090896112817a906b12ac23f45818df205e21b0c8670b160d821d6c8f910ce16043f58360825723ec09583ac90631b6c34b4285850a0962417c4eb121113961e3830709c91f8e68c847c81631f8c68440ad815a02c4268482d88ca05e2415c4c10ee91f263e486e680e723b40708072904b21a41c2480385d60e12400c65b0895086e10d88fc8fe7313428147ed87a2124c478477b91e2149c3bd47c184c6305a3bdc49307a11c76362871c8a9f1d0c2a747798106046a35bc4c50ef50e866368c850b3a32041d045a98d6e16a228ec77b134a1de2136c7bd0c3d019e280809300cd092613687c10491042623b8108849f325c153424d8d0e30da0ccc1990a39090e127824d04851806195860108de194a30fc4ed0c3d09ce2c4823303ce07d4121425184e609423e6c7cd0dcd017e550805f153d19264d286488fc3034c23447d9989a14a23e2cc790a7d136603a84d887031b4403341039542040c54f40a18eaa14ec050853504b60f4202bc8ed08ee1a4c1c0403f807e015a394cc87193513964c284e48adf1e243be42cf859e343214bcd0900f6342a040c46b0c0501fe040807e84ff0a5c13f420d841a09fa2b2c2970add0cee106856e84e70cec13945038a06159234ac50318e514a62818c70847708ec29441cd839a14a2282cb2f0a090bbe16882ee886b10d447b4287872a0a1a331c8770e52198a180c3990601185634a88f6886310c447745cf8c2a23f22cbc59711e907b60f685ce811b006c04647ad82461fca26ac5bb09a90a6e3ec829a8c5f2a8454f87ad0c5d15762ae829a8073069c01c81ae813f1f1404f43b598f23202124c3b5049119ce27884f302f112ce5bb8b79085619ca1f9c3f309651f665a5855c8743326c64b88050fca0b8c6758d0119fa3444686847d08f20e82364c8010d9114ee625853a8f8b1f045c040f1954203c454f474f95422a7c3a7862e8f83124c5b145338a660a6a3d6c00500bd1e865bb844516f11e765bb8b79079b06d41e6478796ee2de412d81b9036a122a3c0c3fd1a0114ce25385328b0730fc62080a10b0517f629d87d90f0105660ac85fc81fb03f407f4269973609a23b9c7ab0c851dae68481631a151d9e59685048ebb0a0c3b944bf894612fa3aacc490a751d3e0c7805e8e7b11a41f9453d87e62d5a253c3f3099d0efe25383be87a70f4c29e47358a6a0bf429e470d984230ca37dc6db0e591bbe624853b18d91b9e5cb82488dab0fcc5ab8b6a8d93200c1ed45879a1213d468544318c16161c268433188620cc213dc27b092a14f2356c5350a791a9e0a2813f07b51a5647884a90222075a344c3b109ed11fe47888a908fd17865bb846716f10bbe478867f0bc20bbc0bf4319987e172c62040a7814e095a082c7d5020909de26b831907d609da339c6671211197e477860b0b0a13da324c7890e19191e2c584b88c7323bc307845b0851181e58886068c3f1f4c3d84617889e1372303c4870c0d0f36233817a87430e8425383cc8c0f0fcc37280948bfb051c2dc4137826e1e722f9c6bb0b55177e0c6817e8bb71f1420e45d784f614f2216c477085916e6398897d0e69160e3a3817e8aef1f2c3d8454f8cb61964312874502fd0f3619d83bf0ce50a8e2a783be85031f3c3d841878da60e7a04acb3b012a061a105cc55012a2cec14041d398aa025459d87670546185c0e9820b079a32922b6cb3b012a1bba29ecc550a79001e59d80950ece001a1dac09516760ed22b2cc550aed0f1662a83c482a702540a943af98aa025459d8767075d09ee04a8b3b04f5149e04a8b3b0a4d0e1e04a8b3b070d121e04a84868abb025459d876a84eb025459d827481a7025406943f396760fca13ecb3b012a09f22a1cb3b0ac9002e59d800b168e2d7a1c8cc55167602543b3854286770cec1c843bf86760efa29dcc5518b914a659d8b448a0b2cec5a1450398aa317a21ac4e7060e05fc0a484e4866310d41988374826704cc18444ff8cb217ca13bc04d0971090659d8c55012a090429e847304ed13d60b1818d0dbd13a610f8204893b160c20b426d8a52092202dc8ed0fa609b2024c04902f5010e021802500b511ce3ec8c2a867723ec6a983fb1aa904ee5b8833a826b)) (q (ReplayFast.packedGroup 6 0x8741f182b685cf23ec1a482e7024a0fd406546b98de61ae2470c09507a2305c35685a50481237e35683890bc20ca21e9c1a907a51f963f28cea91bb12543ec48db96d622e21f8c3f107da241a46bc6db073d20fe47788670ad21a8441f817e919f307c42448cd889e0e7a0cec19d0ec1232e1e880190535149643385248907308424148c983aa230a463c1990ec123161f18878918723d44a381ce918323dc03482b48d731ae42d545c7829e171c47748bd9a12216c68548bb8fe611cc281481d8496229c57f45439622150a294c5df094d14163ec852908e711cc61942a785ca0eac11c82a6819b01342c588f907c60332125c24b0ece141440e846891732d2c47883110dce124c5b184a6916f1a840be46718cd6199c338874312111f963f28873192d121e4768a890aa6121a45ac7670dd6034a459c4a70dd60252456c2f9044e1b8a452c8fb07560cf231bc1e70c6e10ca2b7c4bb0add1e5e47b88a909c512b625686a08f27073422b44eb89d61e5c3c9817e91131f543ba487b8cfe21ea442c469094d153e2a784fe8c031f2c300488391e212ac45486468f93305c3ec85290e3e30cc00d8389183e14f43e445db8bb623da069c0d30ece141440e87e08a87216458c8505114e2bfc3f043cb8a860f2a106c4cf039a159c22b820c82a721640a94529989e14a234acc4f0d29140e62785028d0f313434a45718d0e15c243ac68718711a0e341857090931a0c61c46e797061b9a11dc23b16b5002e11d800a839b07345ad44cf839a002a04ac095099d122604a8b568497092c244455b8496156a069c0d3091113661cc821b070909961328178813f027c444400d801a136241ac41510e9092604f8248905720d447845bb8b7622b224bc4fb092d038607088ea8e2f026c42446518ca223e217ac2f511d51abe3e7882a823b021408e44c98e321c5c26445a991ee07842d4817884fb23b454586d904f9050e24281428797159c442437586ea0f2a106c2690419050e5a58543110623f446a8b8f02862d642b3820d04d205ac3578afd03ee229c0ab4885914a0832441c8d511de23f4357485981a6156a421c8f316c2124c42c40198bc2006406c88828fdb23c4255879e88f70e1c23d448b9542158c54f404f809e23ba23dc7ed108503c607580f1091611ea039c8ed012607bc03946198e021ec2019c035006613222aec4c50f9e1dd2054c3d10aba02a444246018dea18022fecb23164a006430c85868a7717f43aa453587f614721dbc40d05ee0f6216ec7550a7611cc29a400985ba0edc00448af91fa0572387c19509091c0e0bf858b113e16b40a841dd91e61a4c2cc81dc87971f4c1e54143839a08ec0fb8b1102862bf21bac7030e1e1cba0b0c5cb06ea0462090c161132e048233ac1e70cea073a207c40f04a122b62cc8332823b026c08e48ab82460b94277463f8c7e225a204c1ef07560b741fc8408888f23c433f844689b3198426c48a388ee1a4c45148a79622114427048a582d609a209cc139026218122fdc54d045d15ce1d183a9120d15b62b684ce893b127447c425f8bf6097a1d7c3af191915c62b8857308e630da234c24b08d1228e26287d50a91138658c8766822b08f4270410b821604541dc489d85ce16ba1dec8eb08460ef244dc1e903e2241a365ca8b037629d2095c12b067a032c096821b0bfd1ad63e586d30ee9099636586b504c921665b78b8490a7214c42c8908903f164c40f45df81b2177a44cc2fd0ea9223626287cf0671192e0bf84ff097a1952141c4910c950976141825c91132d2c1244499893223b21d7c3af191d22161c4862e91070e24245825a814f0b4c053478f882a1f2c3954127824e220a313c78f0c4d220e0978448910306a41e840a198661d540508c40835317840d4425d843209720b4c72b02d21cca43fc8fb07460d0c19e487d8dfa0d9a21bc8ed08ee10da05dc17f0d4202ec30241b5836a144a401c8fd071e200a43dc8ef08be1afa0d4c49304b623cc001838902f500c601880410351177e30d85df031121e60cd83d88397077c0e5487582f21b4c132487387ee000c12f450991e22284255850890930c1c366884890df01fc0bc486b80ea204a328c867082d192639f86508bf323ac06180c5006a1b022e4c1d50d2606ba2d2c01b0e3d105e20b88f881431d540508747187d12d63f287c51931126e25e8789117e19243f84497893612d424b456d8496169204ac56d012a23ba2dbc3a90bf10fee1fd88fa80bf022c04486d900be23b2272c8ed09da1f3c1dc44118472104211dc23b164607340fb8aff15fa2524592439391f20e4c43543d787ae23da200c4010b6d092612488f084eb139447b42738b9209ca04fc275013d212e13a884a90bf217c47c44f989f223ca0ccc29d0331097e12f8c8c8033006400a81888037007c00d818882fb04b40be860490db00d405f478f91fa250c1c2473d871e008a153c38f0b4d0a2e1538c9719321244632853e83830a2c0e0460791e2162c33f881a8bf7063c1fb45a58c0e1cf21b1c6a104590d0607f86a0867b23ec1a0893f067900f601e802d0351097e64780dd0bf501be434806e81ff1b341b1872d0e8e097a07ec8f1113e172207bc0ff01fa03dc20f422391de23c42c581e7089a034427f40e181c21692108c211044510663c784dc81d31064074854890d3) (q (ReplayFast.packedGroup 6 0x154c5448a730eb2156457e873b08f6090448a87868a9b23f447a81568a0b2384194430991d6015c479403791ea23ec01b82a711f1097e47b84ab045618e4184403791ea23ac3ac88ef100e23ac47a86f90eb223c42758c1711de19fc2c5889f16962d8c5c7825f08c600dc5398afd04962d545b588fd0dce22140ab4037983e00dc2e686f6806f23f411c885511ea23ec3ac86f911ee23c4475825f006e328c5c78a730ab62bf4125820d0f2609a42758c170d0631941e282a719ca346467c85050faa247c63c862284bf23bc0a7403791d623bc33f858b08c613ac12f83f7051215a432f854d006d1be647a88fb0df20a9c47c46f991f623d447e823907561d6447888ef11fa22fc42a88eb0b1620343cc81230df11e6645f87d1091d1be62e388370df11e46090881f02fd12b6306861109590f4e6848d0b0d1a0f4a069c0d310391cfe20a826c877b23ac6848d0b0d1a1bdc42e83bc823b160c08e42cd98560b32372c8fd02ad0ef622d83bc81e32a2c078847a8ce707ec339459f87120c422b5c13f0719117e40282ab08bd123e44f85ad112d117e37288470b3d109621286f6885323bc22f8c8d191e0fdc3c887990c1e11bc39f848f0ad610a2498c4910c45249e12f86228bbf007400b85de9177005445d459f900a0aac3c088550b3d21ee2448b6a85070d4c6328c1f11ca0a0a23ec58308fa1d541c48c6d07a20ed43568805096a249a23ec58310e61d54636862319022014155847c8cb719fc2c58628864334243b58321007113e63f3884d09690a0e61982828297052c09f83e487db23cc25e865b09f10ede1ee83ed076d21261da880487b30f741ec44eb90f623ba1bfc8eb093e0dfa26dc4db09d5211e4238ce4896b150425a43b5876a1bca3eacc790b1d1a6e3be869b07c9141642485048d2f1f5434b491d917e1ada141c283123a24c242ac81510a911ce25d83b8850711cc2c7891f125a0a0c3114429876210a4484488596222212243ca73090e23aa49ac38f0ec9216e615826906a6216c3ec8311003e1c7a442c8ef15fa114444248dd8a7631b2382c80b10691b9667588dd1266168c128870505450e4660b8390812b129c372809488fb1f9c23e878119ca211c2cf474599da237223ecceb11ba24cc3a2847c8597323464782c5059615ca194cc2b06520902499c5a119f121be1e0886e908f0e9c47d47358fce211c06e87350a7d24c62c78c65125a247c63686230eaa005412f492d98f2163c64086f3123d20762ad881c8227196c08981d6830322fc0c0492b8476115a365c4690d961f82494c2b90a0d0b3612682cc924715f463689228a670a8c2074529863219942c142c9835214a20c4cc8d191e03741648795031214ca261c8bf0985249e3c082ab0b3d1a6e1fd869a8a6706a429943df87be072a45dc6ad0a811bae375824a859f161c12f82ce905b1b44416455d8db615723c2c1e303ad0ece3c283b2859b1fcc45d82630599249630981da8fcb305c2d245818fa216023a2ccf911f634446898d091a161a3467e835b0fc919c633887450cd50b061f182c083ff0e3c0ff49238e52247a375c6eb09c1054e640890f0ddd034e06986eb02a5167e2d0859e88fb168c23e4575985615d43e086828d2f1b4c34b49218af2188c48fc7df100a1674217859f8b46344423ec25108fa0a8a1e1cc970785151e2a38d0e87fb0ff42cf48dd87fa340a171c2e30b3d1bce6438c9c8b1f32142c74567990a3272267c4cf0acd002e00585668b4735042d145519a821542151cd41054500ae01588f2880f235447a409d8de623c2006c09d00190b5e20382d6915b22b447d42a7854e23f238bc0870e2d212e46e81188913092c24440d981b2212a3b3c75b0a39054e0a9876691330f142be46e9913231b21e9c35910ba1ba41e9491d921e1d5248dc77109b91cce3ea8732805701d401581b092330fec37144c7816222f4263858c84af00d412b491781921d02261c4c30ee9072610481c90631245600a86ac92270e3c67248e18c362382398c75b18c901be03782fe87d3051c1cf438d8e5a26b439842d7871a0fa416b81ca8aab02c445e82170aa9244660b86908047008c1e645298a520f42419cd091a161a341ad862e8d0f1e841e840d98c36036441944738d0e11cc34a45d7816222f448441199856093442d4037806e046229dcc21186614ea194c7c10bad047660b86ac803f2de408e8b76803b007c00e8328921f020c0428582802f022c04d8582802b005400b832890b71f643e088e4906720cc0c445559a12342c05886f710b615521f7c5c102fd006e00d862e815329d423488eb094e02a21ecc3ef07b1119e3df815108cd24361f988b8916b0b746364863963222d2214c8630851236e5b188da889713fc225490b91f222a435d8354920f0f340d74127824e17340bf444b889605fa482c7550d29240e1f384d68b4b307c2d243d38e3e0f4a15bc8f705a601a415b48dd849a2372480c311003222e2379cb630de623ca2d2cc170b49239660f88e48f932d8c4798c1706a61f24282861b1172307a2d2c5a50142186c25345a5982e30cc05087550b4a129a46dc53d11b523fe29e83f288f30b240c4409f88f2027a474c51708e1239e238825691cb21d428246f3969617bc37948e39696129a379c8b908f3006418843bf877e346423c42b791ee) (ReplayFast.packedGroup 6 0x42e47884a5021610ca118c23111e10b4613083bf081d08c6203848511de03c447688eb11ee003445084ab0f7a0b44276867f062e108c2c288fd107a103447d82f70baa156411584d908ee04dc11843978cee111c130840f077e34342a383d3072d12163ac8484890f120c45a8c80884b23b43e784ed0aaa175c272868b0976109223fc9050f820b7223ec2b30f820b3222dcc650ddd05660ac844309de04fc2dc424989fe05fc2c98654827731e41e540d98ab6034c0e684cf0276159413486830a5e0f146468c8f01ba23943cd80d880af03c402b88ea800f092423d8c21000d027e43d809e88ab156c375881c8897150c42c8862888f344c3f144359a221542214cd110fc510766768cfc87e7308443a43d59a32168a130cd1904c10f2e281858e878b0f142c743a18fe615e21bfc5030af10cd6281857c8277122409d43098a7a04ea16ec2dd0d290b3616e8c6e85671d5463742a983ea01a43cf88f6850721b4475427b84f60ca213ec3d50d35044e08988f084cb056c47e425f916615b20a7c27d11da2a2c36c848881fb09a41e5857481e3003407888fd11f603f447983f504be0aa400680f111fa23ec17b80fd11e60fd4475870f11e2227c242826511de033433f83c10f96224418484b903ea0a0c0a742a991f21c3c242841b053a003c3b0428383de05740ad82b110d61d8417880010b6218b436d84410ee9099647e8485029903f612f88fb01fa0a0c00680f104be03f413288fd11f6053447783ab04720bdc475882511e219fc06687d1113e0dac25086271002116c22a822b0e050a0e25088f884ff1ad4437426591aa23d207ec27f11e203f447c88fb01e2003447e82f7071e0f3c1a5881f11d61f443e588bf0782033433f8485029a171c23188951116112c2dd86cf106903f600680f111fa23ac47887d10f9609fc1e080cd0cfe227c03f85ad10de200420a88d111a60994369839f113e03f4223817f089e1d34312427f91fa1214477814c84bf1034006424b8bfa129c1e94187924e2012078c0f111ee23ec475824b11aa23d447884ab04be23e4250849b04fe19fc0fd845f0f7a1f2c3e883c1086a05e420a818684ff23d447e88ef0299097e47588f711fa220c477814c849723f4006840b11b223d2078c0f111e103ce33f87bd04bd03c647588f711aa03cc4778ca3092206ec63c80f0837719fc47b84ab08fd03ce47a875881e323ac47b87bd11aa23d400688fd081634645a58b8f16c6318c67c88fb14e6156c47c8ce7074e12843728c2b162220744958b55041a09a45b58575078a15e43ef80f111de2bf444284690dce10745b18b5516d61f243f283a081e323d407940ab91de12ac23f40a18d761e5a04acc2b0a09003646a800c806f177c14d400d91e2025401b8c2b10aa2e3c47a8cf911f629cc2ad88eb014223bc57e824b1946346407884910f7a06ec5b18793041a09a42ba827f11f2339c1d386e51622114423488db059a2d2c0068c63083a04643f28922801b23ac0fd88f911fa0b941c7833511e619fc14188eb0cfe1f2c25587bd01560acc15282a9001a13c41bf86190fdd003647a88fd02f200040068760850712bc18a427f895619fc23f41bb91d60284477867f006e1f2c07884ab0f7a02ac46988d111d61f443de84ab0f9619fc0fd876902f21054369839f09ce153a055c8eb09e602aa078c8eb006e34646518a7301422bf412588ef012a30ac42a8b8f11ea33e447d855b18ca114413f88f316c61e4c10682690aea0f140788a73014209fc5b188fb11ea23ac01b885505061b945a58885185613ac60b88ef08a22bf41258b8f162211a446d8c1f186631942ad820d0f2609a42ba83c502321f542c583c1194619fc67c859b0902127c2d683a711e634644778c2b029e0fca078c8f919ce0e9c3728b1108d2236c08c892d18da14ec5a588850fca0f440dd801f071203c21f9cc7908fa15a426a87048613127c314428399ca23ac05088ef0b1629cc57e824b04fe2d8c33f8b4b0b362d545b580a111de23ac01b885509d6305c6328b8f14e6156c57e824b04fe08343c982690aea0f144798d19194619fc67c814f0e761bdc63c828284ff028447788fb10aa23ac01b845118ca346446988d1194629cc2ad8afd04960734267867f171e23d467c830911f2339c1d386e5162211a429e813b04d209fc2ba83c5090e15345a583f3121a04643ea891f18f20a0c3118c170c3a10a22a6c0a111de053a243cc6514e6156c0508afd0496073447788fb10aa23ac01b845111ea0c2447c86e5162211a429e813b099e2e3c134827f0aea0f141d38ce7092634646518c2b19f22d843e68119125a31b429d83d11696221222fc6590d1d0a0e1348c6518560a0c188801f071221cc42d892086130f043cc40a191ea23f40a6409591ea02544778758813b30ac14d88df0651025647688eb11e20e9404a81fb0e7d02565398a8911d623b42a980d30ab607345c78b4b079600dc0b582690aea23c4615885519f223ec63283c51a3215345888057090e2d8c04e8119012a23e467383a7194606ec4968c170b4a31b204aca73151223ac476855301a6156c0e68b8f16960f2c01b816b04d215d463283c50a9a015c5888487013a04643ea8b63012a114468c88f10cfe0c24615885511ea33e465181bb182e307c0508c6d076a117c25a88eb11da))))) (q (q (q (ReplayFast.packedGroup 6 0x117e3f3853f088f151420e435f91421b9445f86570c9a113431d863d0c6a012c31542ef91ee12ac47c88a10a120bbc046c277011a0592171c3a711fa034c394880505c610bc2148261081e0efc68686770fce31e464042758b1623dc43387b90d8a156413a411d91ee12440a18b8f0dca2c44545844b108609a42ba8c6311e6124c2a18b61169617bc18881191132114447686d919460f7c57e87e1094e0f440698729100a0aac22388f309262d2c5b0845116221f8425383d1117e0fb461588f711420ca453a81fb078212ac1af845f0bb60472223c5410fce33e420e854518f214fa09ec8f7054207ec1e0835f0279107647e8745083a16842238261081e12141df440599f215a21efc8fd02990e6e16c839b080a0f7a1ebcc8109f10206307808085d31fe41eb403f87121e74174803e8b772d8c4798b1111de2bf42a887e112010f1e3b9810885130f1c47b40e381c600fe0178289007d16e633f88e90c8d16a65c783d11696129a133c267114903ce07988f68b4b23dc45486e515fa07dc45384511622236c2348a750956196a2d1c10b0e51167e5b18b4b0bdd164e53a88848b1f23bc2c288288acf1c5435f435d90ce0d74195845d0e39054e63188e50d22318c47b86230ace054c08d427b88f609ec35687db05b515f607b80c68af331940c345598ab223ba22cc86703c216f422c88ed0d82165a2b6c8050ad323e467383a704bd15961fd848e8a1f23cc287864d1191042647687d30211139e3ef8623100a097c12885fd0fce129c273451f971e147a2aec09b0112021434982488863219c2d685f108b210c2156c4d502f101b6156806c8ab7162c42a81950cea166a19dc29b0905053e45f888c80172e3c005833b0d0614bc23488ed1516053c36c89011696239423d8623021612822acc45d10710f1e3dc83c68a3f0c4428f8550880f1a4c35543c3990210bc3f3840685bb24141e182dc89e3228425484970b51069663288f719ce23e447d8cf9074e13c418f815d07c5068e0f781a5034623b42ae86e287c70f8c158889c8aa72c444778afd08a21b2c25345518a862c444778afd08a21f8436a454d803a32022a5c6230503201412fc8fd0fbe10d2127c8fd0ace093a00dc0930a020a04476401995121f8453a88ed0152186c00c83d1151223b4253801b04bd0e86615824d11fa0f5463284910f720e8460b87df0d2210d448284ef883620121eacc2b049a23f408c84ef078a06241ea454791f2087438f820907ce011a29ec8ad0cc114ee45f880c830f23f41a9884b0d220f1427887df002a243c0c3843487ab1f7c31183d48a6722fc31e85e28a0b0d241a5881f10e5140e47988bf07da1bd43e5889f0b121afc300845d0c9d13ce44f8647093e21ba13cc8f90b161afc433845d08cd093e12782788913201425a848889e304ec3ef86ef109210d2277cc2b01a61c341da813b09dd101e2148406803b30ac4808691003913be3ef83d489cf0f44243427984f210d621782e30869133e615824d06fd11ce20a882c87ab16741ea880508e6103a164c09d1901007606986ef003a005c1644435885210d42994095982e025204ecb6311e6232c04e847c88db09a423644a1900a320425044b98fce0942250c7e709130aac12842a398c6034c64086f3100a083c04f82518f0216841ea8251054610a422388470ced037661583530d2204641e587df0b3a0f5412882a3085210bc06e880488e711cc151409f98c6034c640809e890b3434423854688f323c447b84ab05dd11ce217842888db04642cf885a887f10fc1df400b8016115622a823a8897112c11d40dd8c46159c6468c8f01ba32043d286e888471ab421187e688b71a4422bc8ff117110963f38329084711f4640441b8c460ed4248845a85170acc1da8c810515027e631809e8143028447b437f98560dfc1d087c10d211036615870d08fd0ef64888904866b11043be431798ca24c4402403796c6241401b847e812b027400c8094859b1bbc0698c41002e1a1a118c2b3190108361e2852f11ca323464780dd08f2236a0e8cb7716f206a40e6c0870ce1055e476854b08e5042e24188b481e3124419a409f813e022402b40d39856237204fcc6311ee1f9c3bc805798561cd2006c00d081a235447888fd046223ec006805711e623d40ca83f5083623ac24288ef0cfe003411888fd019a23ec17b889f01e223b41d287cf09da0f042d6809f075608e4250810b00dd027e61588fd0462003402b88f311ea03c447688eb090a23bc5b18b8f14e62a240ab8b110aa62bf404f84eb182e114414d84830ab6034c0e6845704d2233c16e820d0ae219fc066889f0f9e13b46518cf916960c5c085809d18ca074447687cf11d613b46848d0b0d1a0ef442e846d0f6e1f0c34c842483a30b3425a813b076a31e440282ab0f020ff4214842304c2323464780dd081e07443ca82fd077e06a40e98488883723e420d800f053a1d82252c5ad00dd122620e8d0c890b23f447a814c884712d43c0842904c2103c1df8d0d083a1f142a2440784c219dc2078d0d077d01be47788f9070a189c412806e85a32e3c14d88f51856027416683b5100a10bc64085a1041612d406e8677052e111c68682d08787007400b8880862f23c433f882a84172e3c47a853f078619dc2238261081e0efc68685470d1a0a5c2c185e10415) (ReplayFast.packedGroup 6 0x188c40282ab0ad209442f987e70802320460b8b4b0039005e57e86e5162223dc1368a7508d230ac22888a118c6328c04d8087002e046c44c80a1100a0aac2b48251011a1b0c3f38c170d221bbc2a086ad060e0f6c3d987bb0966238c1e840a191ee026c043811b002e318c39486ef05122442040c7d308ee180c21d86a1028a1e9c21c86a702921cb2014c00b11ee1db447e88f7001601cc3b188fb0fa622840508029095202040968333112619e2040c18d07ea0bac3e988f70f121d4c27185c3043e04ac36d856e8053050c5c780f30dca2c4447e814d15fa07dc453892b04d215d42cf807307ea002c23b8763071e1f4c61588f71142318c65180290e021bd43b28c170bfe0204094846d023605fc2c18899028a060454485bb0d221bbc3948805025e1b0c21c412f99f20e9c47e8ca319ce1f7c2ce842f0852098420783bf1a1a19dc3f38c79190100a647e86e5001611dc3e9876305d6050c5c780f3162206140a68afd03ee229c49582690aea15fc03983f5073606541c78b6308a223dc4508c6304da07ac53a821b0eca11a411e82f111b60c1408c812f00ca046c0bf889900520c140ca81ef00ea1a9433a813c805305ec290812d066e0cfc36d830d073e22740aa802904fa07c40de857c82f723dc1368cf90dca318c6518b1119ce1f7c0bd82e2814323f447b800b00e623ec1d386e501e62d8c22888a118c62e3c0a18ca3162210541368a75103a24ac134857519f206440448083011612a4278811b04b6305c0a68afd0b3e11a42d4831108da034c44c8729100a0aac2ce80f90f0210a4130840f077e343433b8ce701421b842cb41918dca002c3b188fd11ee01cc47d841501e609b41fa839b05d6065423b838f114207ac10d8765047a056c3b08305025e01944488104825704ac19b841f06ee1cf20c0c19503de11041d940f998f2027a032c0030c1e1824096833f03fa0d0c1a2841f037a226c03280f9018d05ee5a58018827b001413687d30a260aa41e6802f102e0ecc29b86ec825f0fd41cd82eb032a1b943058609025a04bc19f8631118607c407b878482671b0c22183e906a9047632b88f681e7002c47b876309361b943498407023a1664116860f01e5047647b84bf082a1b9420380f30d2e20b2079c8f70e2e05fa05ac4c5117e18aa058c415010220b439387e90fb902ae08d86f70a9502863e98477020e042421b80a10da1023620a84770b1623dc450886703c216cc20085590b5a0fba039c6e5001623cc3e988f7097e01cc34b85f080e7101c0ee84c5117e0fb420a862b0d2e20b2005c8fd01e6215447e8cf9011a01cc05880b511ee12446318ca3029a1d8c05b8c17001629d433f80aa801723f45a586e508a22a2c2a18b8f1622053457e844b02d609a463c800a81e723bc0a640d18b1623dc45085b50a4902de47b85b504ea0d843f48430811b023415388fa80e72e3c3728b111516112c2a188ed11fa02c45a5816b04d207bc0468073016a162c22888f7092208e404986d91142318c0a18ca308160f7c0ca859715fa1d8c33a87e108ae15c405b8ce511f633e42e7839901e6076c068822b14ea184c144847b01c6305c1f9848302161dac47280f10e521f7c402859d085e10a4130840f077e0b3c63c8c80816f023415388fa816302d42c586e508a223dc24888fd011a08e424a8b111516112c47686d91142318c5c7814311e62d844218493117e09a440a80b111e61b9447b88a111fa20545c78b111516112c421826909262d8405a84510922023411c849511da1b64631814319460f7c28f8afd0ae223ec67c82a70b9e33943b1839901e629d43bd83f30fb222643ef8c790c4620145a58afd11e6124c5b0845111ee124463180070dde32043f3841d0a8a14fc1208c170b6a1ae413a843106c102c6406875911f6048c57e855111a2234c15383ab0c4e20941888ce501e615c453a877b07e61f6444c88f719f212446318ca31696080c00386ef0e52201412f8d0b117a02c417440b5811a23e415388fa811b23f404688ef029902ce39488990501023642a88f7011a02cc24886e51516150c588844b171e23b447e8b4b02d603f4631826908a206ec53a884108ae046444c86d91946053457e847b01a61ca440282ab11ee124467c82510fce31e464040b3811a2e3c3728b111516112c2a188ed11fa04745a5816b04d203f422888f7092223ec36c8c631946053457e87e108ae046444c80b31696114447b849118c6060409e8a7508f6034c39488050ad233e2059c0b514ea00b647b88a1095611843c587bd044219fc150814d11f20e3c1728509095e04cc13b81e500060bbc1a4817b079a02cc05b802d00ca1a940c887630ec20bc40798713103102d6651845111ee1244631847b01a61ca4402856919f102365c788ed11fa047447d840b0b2e1d8c04686e511fa23dc4768cf90f960d7c5b18ca318c62c44545844b0a862d2c0b5826908a2053457e87e108ae046424886d9037629d423d80d30e52201407e8899055602d45b1801f0652150463c845e816b09d404a85410fce10742a28c790a7d023647b84910dca2a2c2a18b1108962d2c0b580fd18c609a422888ed11fa053457e87e108ae046444c8ca319ce1f7c47c838f081607bc04981950cea0bdc36c88a119f20b8c23d8a750f7a12ac2308221016a142423c878b0119)) (q (ReplayFast.packedGroup 6 0x16ec08c81430aea30ac1b08c1706a61a4407887df16c62bf4228847703aa182409683f500aa1d3c14d852719f2339447c8c2b18c623dc47e8c79092217cc04f8623105a201437b842f07fa0e5a024c7d3112219e201ec8fd114211dc3e9819511f222541b0858b02661a8447d82f707ea00c410d803d0a421354096817f007206bc19f80550006012201ec8f90be6228423b87d3032a22541b0858b02661a8447d82f707ea00c4438803d0d321a2c2fb86d1105a234444887b102fe1ecc185866910a6136a01ec6e511f60fd417b88a10fa623e42c5889502661a840ca847703d6182410d812d08820cdc36d8891111100c647c872f0e5605f436d80cb00720cdc03d859506de0ddc2748354805323e42f985f0802f002c47b876d11ee228400b8031002e022c041825b11ee022408d80f316c6002c3728c2b08a2318c47e8b8f0286328c588826d14ea207449582690aea00a467c814d15fa167c23485a90622034c3868119049a1ca40788805041e09443f38c79190100c63d386148053005c01481d500161f4c03988f7114223f40ca82eb02b600f42bf8030807b23dc005801704da29d43e984f1182e00f436d856e807b33e46518c63171e03cc3728b11103a24ac134808b0106096c47e8073029a167c1888119028615d4615824d11ee11445b18afd08d202242d4870d01e2046c0698729100a083c173871f0d5a15043f3841d0a8a31e429f4031804e0204016c6db0add009e18286750b99005e01481d50ec623f41c780f300161f4c3728477185601cc47b88a118c62e3c0a18ca3162223ec67c82e5029a056c57e801703ee1c0437a8415114e1d9460b892b0b3e11b41348575004e056c0a688fb05ca0e3c3e9819507ea04a407c4027804e1bd437288fd082a1c040ae88fb05ca0e3c3e9847711ee22840e381bf0cc207ec10a8205006205143a3838d027e10e2013c0270136021c0a2811b113200b447b86c3087100b62b48805014216ec4808a8908d200b453a40278dca1d943e986a101f20ffc1fd811f101d005e47e807300520754372800b0ec623ec0a68afd02b6057467c838f01e62d8c615845111ee318c5c7814319462c441368a75103a24ac1348575004e167c23488db0232093401e88710eca17ac2fb823d0cc20c1433a8b4b002e15fc290804f182e1a4400e849101e21ca42b6401796c623dc1368a750dca2d2c0ea867516222074495826908a22bf423488db18c604640a1857519f223ec34c8ca3002e31e4248852f0c462014107856904a220fc04687e6807b1b9447b800b00521d8c013868b0fa611dc397872b02821a841ff803d0b22047c0bf844f101e1d344688368807b1b9447e88f700161d8c23b87d30e5e1cac0a08c63171e03cc588826d14ea2074495826908a2053457e846911b604640a1857519f22d8c6518b4b110a31e424883670a5e10044168c1704b60f44151403191f61f4c23b86a107fe05f42c8811f02fe203c001805107f61b6c065841f006200f40634129810e026c1d985dd0882224c19940f98afe1b943b288fb08ee1a841ff817d0b2200e40bf8003083e032c36d80510e5a081406a821509ee0c1433a408d982e1532042c15b02ba0e3c3e98477032619841788001042a1b440bc84010dda095c36e402791ee002c13687630052075447e838f01e61f4c23b8073032a056c01388710eca17ac2fb823d060a19d404288950665021600588f7010a021c04d87d311221772042c073032a23f40ea815b047a0c14461800b11f60fd447b808d032a1a2c34c81d50fa6228404286310cd619a40d6830b00ee186444886b50da102366318b8f0dca2c4447b800b04da29d440e892b04d2114447e814d15fa11a446d811911f601cc0a1857505ca33e41c78b630fa6328c0bf8003105a31e424886d30be614bc311839f19ce201415580d505c613dc2d4804d03ca1e72013c19502b623ec1fa839b05ca1cbc39586db028221fc350817d019600e40d38337068a107c1d4802f01ee02043b08305004e174c21080c48103003c10a811480531d8c47e838f00161f4c372847711ee22840148183092e128c0ad82f10eca180c35081450d8e15ac27140298ec623f41c7800b0dca11dc47b88a10102022c25480290e021d9430188d111a61e9c04640298dca002c0408cf911f623dc04480830236022c12d802901e62d8c22888a118c623f45c7814319462c441368a75103a24ac1348575029a2bf42cf8469062216a408c80d311321ca440282ab0ad209442d98c1701f1023625684de810300a4372800b08ee1d8c2df88fd071e03cc3e98c2b00e6114447b88a118c62e3c0a18ca3162223ec67c82e5029a05740ad8afd03ee229c49582690aea020410d87650e0208f4178826d0cc20c1453a846911b60464046807d0afe04a404d80870142046c40288990ad21484361848f025a17a446883fb066e0cfc36d8349061e0e7c14781550e860f6c16a82070cf60da2094c8fd11f60b9467c838f11ee318c65186e50d4218240968591023e05fc40783fb18f2019419f84910a5e188c16c81cb100a0c342b4408d98c62e3c07986e5162223f40058763029a2bf40fb88a7125609a422888f7071e228401480810eca1c041368a7508d2236c08c81430aea167c03988f7001633e447d876301e62d8c23b8c63171e328c63c84910a5e) (q (ReplayFast.packedGroup 6 0x22b43308026813f1a840bf817d09a2035439b86db1232225a046c7d304721b440bc86ed0dba1c6c01a84f504ce0952024c8fb19f223dc005858b0fa61fac3f486d10f622344469888f0f660124046807b0d420ec4254866d0a0d023647b800b0fa61b443d887b311a623445c786e508a209b453a881d1622115457e8469061209a40a18017054e023460b868319ca162c23b88a118c623f4651818b0bae027c0448083023a096c08d8b6311b616a4472810b0165027e23b818b0f661f4c36886ed07321a842688035013e0e644508139026e024410f875704aa0704417409f82fe1db4416407b91ee23f400b858b0732132c33d86628093026c0438104807323f447d815d0dca1d8c5c7845111ee002c1368a75103a2c4422a80170eb22bf4234830904d209941538ce519f200b42c5802900e622846318143194608bc09182f905f60d841828661182e1a0c024807f0a4213544078b6311b604b41fd88e50072114440e8b1108aa11a4184826911ee0d8460b88db18c623940968ce519f211dc0ea81ef00f616fc06887230bd2027c043811b113231e4055409f91a623440bf88b101b900e633a802705c206bc01c8b4b036a2a2463c8297003218bc24880d901e1012603988fd002e23ec132822f05f20c140ae866105f6060c01682a711ee048c1b086e50ec633e42c5802900161f4c4508b8f009221dc43880a1013e1d8c47b88a103aa07bc03d81bd016202dc36185c110ae057c1ed87970da20c2c06381e2813f19d45a5863f013e1c243e381110cca0c2a04fc8f704da29d447e87590dca2d8c4428c63054e08bc0918361182e114440e8b1108aa2bf4234830904d2115c47288a10fa6060c05081430d063394651809f0136021c434815f02361bdc43286c911321ecc12f84b3100a0f442d1409f854e08bc0918361182e1b94228826d14ea207458884550eb22bf4234830904d2115c4728b630306050c3418ce51946027a024cb8f0dca114447b800b04da29d440e8b1108aa23f400b88fb0eb22bf4234830904d2050c01682a702460d8460b868302ba0bec0c1807305f2198413283050ec6339467c858b00521f4c23b88a118c6328c02480510cea2d2c31f845716c6239404f40f1890e093a06ec3fb0fa611dc10b834d00b601dc3d581ab045224243b884dc81a3162c3e9847711ee22840248050818f158402d40b78d4205fc098822c81430d54485821f0da205e437684110db9027e63c84910be60f14416825b09cd014603d86a103d90126361844306aa051c39b402d802e23e415388fa805323f4005801711ee01cc014823911f60eac47c82f70eb20fd42c581950dca11dc4508895009223e42c588a111f623f417b85fb0fa622540a883ab0472189c3ac83f5005a1c9c2b7806f0cf61a04448866280930124037803b0cf61a044488662807723e42c588fb0bf6054447e83ab0472189c13287590d4201bc0be8675115a0c12016c1d508ee0dec0f6812d0d4200b43714029854e23ea00bc85511ee002c3b6801711f233940798c2b00e61b9422888f71142318c5c7814319462c4401486f50dfa1bfc20a8c170b5a0ab43ac8afd03ee229c495859f04d211b42ba8353016e00a420a86fd0be2005c47c858b0dfe18b4096800b0fa611dc03988f71142065415d803b09521b842cb80a10b9219bc0eb403b91fa23dc00586e508ee005c014870111f21bfc2d6841511f60bdc02886fd0be2162c31682bb00e606540a18b8f01e62c443ac8afd03ee229c49582690aea318c37a8c170b3e11b467c812d055a339461588a11946160c350817f0006027c47d82f70e0207540f481f103da0c040de81c50436134c10084d1067e0d5c1a8803502c6108401d409f80720a5c63c84910b4a0f143118691013d02de3d380b711b611a40fd8a74816f1a4424880f10fbe031c3c480b6818f33e447d8b631856318c47b88fd0b061bbc394880504a210d43f3854107a62d2c0fd8592816f12a426f40a182121ea4321409f8fbe2014377859d0785014647c858b11421b0c221886906aa13640a3838c8053005c67288f901e62d8c61580730dca114400588f71142318c47e8b8f0286328c588826d14ea207449582690aea00a402880890106022c2d9811b04b6305c67c809f15fa167c234831108da16a444c80d30fbe1ca44028251086a1f9c45d858680f71f4c23b88f7114207540f783c680a300a40a18b8f01e61b9458888f7001609b453a881d125609a42ba801711f233945b18c2b08a2318c47e8ca319f2014404f8afd08d2236c03d8119049a0eb43f584d5182e160c34886ef092203c439487df100a094421a87e7052e15042f080a080f709a403d40a18b521ab204fc8fd0299023647c81e101a101ee67288f918c623dc63c85f3016e20b460b86f701b9014647c88f70be617c2014c00b11ee012400b88f7001601cc0798b8f005200f437288fb07ea23f417b8cf911ee22843e988f90b16225409986a118562c441368a75103a24ac1348361182e0d4c0a1857519ca2d8c23b845118c6328c0ea81ef03da1824544821b025a01540a6874f15fa16ec14d81190d2203c43ef805109aa160c63c86ad0922027c0a9853f100a111a028cce51946318c3728b1111ee09b453a881d125609a40f78a8911fa23ec17b88a10fa623e42c5889502661a840f6821b029a) (ReplayFast.packedGroup 6 0x23f43b0806903060b4c03f808d8d261f4c23b8697098a05e436886dd01d21ffa039c04d0b0a079418d83490e3e21cc02c81d10bea06a202ccc2b19460c4412684cf0ad22014311840d120a0f443488553182d009e25d8679004e14741f5879b0569010e1fd8887066e17340968362807b1d8c0de81e711e623bc39080d7021a1dd43508077045a081c0d8844105260a442ca81b707f215ea015cce7185601342c2831506560a94012cc170af1008638086e5001623f411e876111e633e447d8143171e2c440168afd03ee23bc22884e1125609a42ba8c79047e19842cf8b6300d2060c1bb837902b61d8c3e988d311a2215461582d31946227c2c5802103aa1a2c0e786751696009444a889107c60a7400888c70ab609e43708ce5007a01c403b8a89182e319414b82fd0eea0ce43f085bb0232007410686db0d421a4420d8c810fbe0cf40ed84f7100a167402c88610a2e10bc3a783af14ea0254105402590aa23cc01081d5169600b447788fd047e08f43308675039e1b94345858b113e1c04005876119f223ec63c837706f2056c3b187d308ee234c4688b8f004e1b84319802b0c6601a43e9847712ba1c0447782d3043a01cc370868b03aa1c0447d823f047a23cc33087d312ba23bc43885f70bd6209c0ed84f7040e202c3fe80350a2e16ac44b82f50da20fec45880250c320c2c2e581fd073e049436d8043067a0c3446040738fae1cac09b814101761a84050402b99ca00ac477858b02861b945888afd03ee1144270892b04d215d45b188d311a221546158ca310e217ac1d784f7009e145c60b8a7506a611a444288db0d22133c16e87df0c46201412f82510d1a092c3f38583046100ae3eb872b026e050435080b102fd008601688ef0b16227c372800b11fa08f43b088f311f608fc330837706f2056c3b187d308ee215401083f51122004405580770eea0ce436d86a10d520cda010c6e5005a23bc380876311fa0de41bb800b047a1d84479858b113e01a40c1815b0fa611dc42a823f05a602ac059802d11de23f411f823d10aa1b9423b87d302b623cc44f858b171e002c5888afd03ee1144270859f16961c0446888d30ec60de41bb876100ca00ac0558ce50b7e33e447d8143125609a42ba8c790cc22d8c034818318560b4c651802111de162c44f81430dca2c4457e81f708a2138449582690aea23f411e88f318f208fc330876312ba30ac1698ca303ce18cc03983310432091460b81d1187e0d4c1888691120a0f2c20d880504be1bdc07680b080431bc40468a890dba1f842dd85ad091e129c126844311621e8435083d109ee1034386867f109e0cb41e580210c461d242c3828081670e7c36d86cd0d4208b4096833707f6123c27e83c10dba119414181e7024d02c606a84f68157198435181ef004d028e25d86f6811b0a0c28d861e80cb11dc2df87d30e560dec0f5818b0db604b425d839d0a6a0cda015c00b043a00b4477858b113e1c0447e823d0ec223cc47d823f0cc20ddc1bc815b0fa6234c468885512ba0b4c03281ef0de2018c01580270c6601cc0dc839f0db61b3419e81650cd5019647e800b05ae08743728477005a23bc3b185bf113e1c0411e876111e608fc330806903060ddc1bc87d311a623444ae82d30d46028c477858b113e1c0437288fb11e6060c3b187d308ee079c370863300e60e7c366808d0d4201f43f584d509ee123c0bf851707f60192051c8c303e2028c23b88ef0b7e162c44f87d301561ce43a1874701ae09544588035065a1a22055c8ef0b1623ec350822d025a028433f80c3050603dc36e8565067d028e1cf86cd011a1a8403e87eb09aa1484247817f025a22c406e40a1840e1d440934073837a079c477858b113e1b943b1807307f622c404fc09f0e861d1c1d88206813f1a842228821045901ce3b181bd00e5023647d86db0da60cf436881790932028c3ff810101f6107a039c1e711de162c39080d70eea043403b86a10362081c27b8445048e165431b85170b890146206854a8093141426781190a9500ee11e876100d2056c11f82d3033a231c15882c1102623cc15b878b00ee1f2c3f84039880a23ea016c8fd0299002e47e800b11de0532005c855001500a66848d0b087a16341ab84210509005e10782508017005c039800b11ee228447e8477005200b42c580390e4a01240468399007623dc01680390dfe002c3b685ac8077225c0a887a707f61d8c1b880510c2a23f40ae87630d4200ec0be853c811b23dc00b8029005a00e402486fd0dfe1c942c5800b0dca11dc47e8073114201ec44b88d111a61ebc3d388fb0eb208bc132876302ba0be40c582fb060a19840c184150c5a0ab404688f70d860c740b6408d80a2009c1fd87d300a21a840bf84410cea0b8448b83b880f7048c11788fa80930a9c47d4039805a162c014800b0fa623f400b807311ee228447d82a70eb209943b1803907320dc4024836101ea054420b829f043e0234393856f002e23f40058073005200b411c88fb0eb20eac132803907320dc43b18049054e23dc1b0858b01ea22840a8829f082e087c046872310e221dc3e986a100de134433d8681013e21c443b88f7061605c403d409f8f6213f427d82ad091e05fc0b880c90f062422046c15d0dca1d8c2c587d308ee23dc45080510272027c0418497011a1484407812d07f6)))) (q (q (ReplayFast.packedGroup 6 0x9a42ba88ed0db2215447e823d047e30ac651802b0336198429d8b4b16c233e43f48457094e13cc12683d114ea1c3423f8329027611f41da8805041e094427c8c79190100ae3e58005117e1b9444f849302862e3c01688ef08a22c4457e81f709c208ec0108a8b0fc20c24134857511da1b6442a88fd047a30ac00582d3194600ac5b083ed0a1e15442c18311049a012c6158b8f0dca00b4477845116222bf40fb84e10476008454587e1061209a4002849311fa002c42a88ed0f9600ac5b085510622093445f889f0a1e0fb42c181430aea1b6465181e70a062d2c60b84a70d220f4448286ad027611f41da8805041e013463c8c8109f233e463c8183117e30ac2288251083a00440e9807704fe29d2026c8fd047a1d82025c8c30ec2060c0348c7919f2012c03b80cf04fe030a025c011091e0f0453a82430ef6305c386847f0d5a04ec02240478dca2c4457e87e111de11440fb84e11696115c615849316c2129c1e8870d065211f445f83ed113e079c32685030b060e42022c47d00870a2c013cc81004d00ae37286f10ec6113431a863b002b012c299400582862e3c372802d11de11445888afd03ee138411d802115161f8418482690aea23b446988d110aa23f411e823f0e02002c479859f0cc21bc43b08b4b118e01d463c87cb002a00ac00286e51622328c005802d11fa00844768143171e23bc2288afd03ee138411d8a8b0fc20c2413485750b76215411f823d11e60de41bb866103de2d2c4638761002a1bc401588f919ce31e403a859f16c601cc3728b111946002c016870111fa257401088ed02862e3c477845115fa07dc270823b15161f8418482690aea16ec42a823f047a23cc3b183790cc207bc33a8b4b118e1d840c18063002a1bc401588f9043a1f2c63c8b63094e01d4615824d0b3e234c468839f00861e84022404391e630ac47788fd171e0e7c08687750f421a8411a83d1099a0b7c386847f05321a7c28a8175008601342c283150b060a940d24043809e0e4c265402b91e623f411e87610f9623b403a818310aa23bc11f866103de19d43b188d311a21c0444f858b0c66166c47d81b100ba043c1cf86cd0da605fc23784530ca617dc3164015801623cc47e823d004223b442a823f0ec21f2c63c80750306231c5a5802d11de19840f7867506ee0de437287630de22a2c5c78b1115fa07dc22884e10b3e050c11d87e1061209a42ba88d311a21c040218005171e002c016802111da1b945888afd15161f8447e81f711de1144270859f0b7623cc42a823f047a1d8c1bc8377118e1d8403a87010cc21bc40f786750306010c67388f918f22d2c5b1814304760c241348575194601cc5c7800b005a008447686e516222bf454587e111fa07dc477845109c2167c2dd88f310aa08fc11e876306f20ddc463876100d201d403187010cc21bc40f786750306010c47c821d0f9631e45b18b4b094e30ac11d830904d209340a1857511a623444ae82d319460e7c3d083d10e1a11fc022802b0efe0fac45081ff008e0ad40d280150d61001600286cd073e035c0e8804480e71b6c19e88fb19f20d241a381b1074e06a41ea8c65114212440878072808b23cc0f78b6307f6221c408804511f633e4087887300e71c7c02c40658d9a1e8a015cce711f231e45a58b63073e04343bf88fb19f206c41d3805d07aa00ac398843280871f2c47688f303de234c46888ef0dca227c2c5863311f606c402e839f0db61b34021866b08a6123a02ec1cd088900f61da8c81100a009e27c8016804323f411e8701005a23bc00582d30dca1d8c3b0818300d2023447e823d06f2056c3e988d311a2215411f895d0e021b94588802d15fa07dc477845109c2002c5c7814311e62d8c2cf892b0cc209a463c857511f633e401088f907c600f40ea8675169601cc5a586e50d1623f40ad800b0e0208f447d8855047e23e41f1821d19f2050c2ba8c790cc20ddc1bc87630fa6234c468895d005a0b4c5c7805d0dca1a2c0ea800b11fa1d84034815b0ec61f4c23b88d311a2215401688ef05a6019436d81410e42009c1fd8887066e173445b4027804e1a8426582070c0a05bc3a581f90141019634584770e5605a42f582070e96172c0fc8369089205cc1f2405d98821f5c1cf88710bd61b6c36683af040e0cf402c805d035100f647e815b001623cc372823d0ec223ec42a823f004223e41f18b8f162200b457e81f711de1144270892b04d219845b180b111fa056c00588f30e021b9447d8855047e008447c83e319f2050c5c78b11005a2bf40fb88ef08a2138449582690aea31e42cf8b6306f21f4c46988d112ba2d2c03981bd03ce2e3c005802d0e0223f44ae837906ee08f43b086e516222bf40fb88ef08a213842cf823f11e61984010815b11f6215447c83e311a2234c3b18065074e0b5c10e8ce719f2050c49582690aea31e403487d318560b4c65180b3037a079c372876311a62344477803d07f6221c45885cd013e1122059c39f0db61b3419e834703520c4402180270d4208b427b804f025a00d460b8337030e0fe463280f704da0312058c6f1151216ec5a58c2b049a1b945888a890fc21c0447d88f9074e339c67c81430aea31e465183d518ca09b424882bf0032133c123870d08fe15a461f84ee811b22fc2038693029e02342cc822d0c1e192a055c8ef0ec6) (q (ReplayFast.packedGroup 6 0x94427c84b5008e319454584bf08e602d2010c8fb18562e3c3728b11005a2bf40fb88ef08a2138411d8b4b02d609a404f88fd0042002c479804f02ba07bc18f81990ec20c0c3e58005005a00c437a86ff11f623f40ae82b10426045436d88f3032a102c1ec80010ec6227c37081e711de162c2cd863303b2077c16983f507c6084401181f511de162c44f88fd0946130435782bd0efa224c162857300dd008e31685ad025a01bc0d7836f0045027e54585bb049a2d8c3f084a711fa008400588f30816013c0ae81ef063e0ac40cc876104260c0c08a86db032a0f6400087630db2227c37081e70b16166c31980fd03be1f2c00282d319460fd41f1821119ca31e404f86f50dfe305c34882dd02761f7c05086bd0eb60cd431640a198ca33e41688a750172145c473409f8db607d447988fd00f20e7c2e8838510a20cbc3bb8906811b074c20e40158ec618d431d8014810f0e04476404f805a23bc2c5889f0dc223cc010819516c62e3c3728b1115fa07dc22884e104762d2c0b58269000a30ac00588ed15121f842dd84a7049a1d8c0de80310dea1bf437f8c1711f61a441fa804f093e1444316844109c9013e16e86e5005a23bc47688fb15122d8c4798b4b15fa2e3c5888a75003233e447e800b11e6227c3708c7918562e3c3728b11005a2bf40fb88ef08a2138411d8b4b02d609a42dd824d01fa1c3409d8ca302b6057420583e319ca1f7c0ca82b1076e0fd417b80310dea305c37f86fd037a1d8c0f3858b0b362d8c0ef803b0c5a16b4220806f07460ea408182d118ca22443b3403b98f207d43e586e5005a23bc2288afd00160b4c47e8ca31622060c25184c10ec231941098211022a0b4415e86db0e9e1e543be4031837a23f40ad815d0dca1d8c23b81e711de162c2cd889f0c6623cc0ca840b0f96225447d82f707ea0f8c13c806f043609bc0f58159026e02ec2f2803080431b9447e802d16222bf40fb88ef08a213845b18b8f04762d2c0b58269113e0014615800b18f22154370803b0ec6056c02786f50dfa1bfc60b83530042079c477858b0b361f2c05c8463093e145c288851911a2234c2d6848f055a18b43a08471077622c40bf860d0bd20ec40b0814509b9008653a802108d2221422d82dc80772e3c005802d000a1b9447e8b1115fa07dc477845109c233e40f3858b0b3631e442a8b6311e608ec5a5816b04d203f46158ca311da2a243f085bb094e093401d86f50dfa1bfc60b869105ba0f2c3b180630032201c05c846318ca1b5c37b8ce507a900ee6158b8f0dca2c440168afd03ee23bc22884e104762d2c0b58269151216ec12688ed113e33e40f3858b0b361b84005885516c623cc07e87630076146430f403b8032103401d40218dca2c4457e81f711de1144270823b169605ac1348c2b009e1bd460b83530dfe1bf436c889f19f21b840fa81e70b16166c5b180fd194629d4234888508ae1a441e5802116962d8c3728a75110a2bf4588846911e6079c47782d311fa328c1e8818907121784311808f052e201412f8ce50dae1cf401a87870c1e1d02010c06300422a2c632809d09220ed4250404f8db2079c477858b0b36227c31986e116c61b945888afd03ee1144270823b169605ac13487cb185601e453a8469110a013c22b8119049a3194206875f0eb60f4414d857716ee10ac54588d111a614c429c805d0cce11dc2df8684809f33e45b188f316222bf40fb88ef08a2138411d816b04d203f42c587cb1856328c234888508ae09340398a8b08f61c341e5802118ca12443af8623100a083c12887e7190211f41948095003e013c30085ed06b901e628c850b0f6101ce615824d19f223f4651803b11a2234c1e8818916ee1784267862300ba0a5c40287d704be24d4672406398561a4467c88ef0b16166c0108c6509221db403c8623055a20142c1820f0846094201dc4770f9630ac4778ca30e1a0f2c0108c650be612443af86230aee2014368820f04a21fac26a87e70b060d746408c170d5a11f2010c0d300420ed4640809b010e20141fb820f097100ae36b8ce48043034c1da8c81100a083c12887e7191a323c3cd883f182e015a002c02b000a124c0a18b8f0dca00b4477845116222bf40fb84e10476008454587e1061209a42ba88fd047a08fc615800b194600ec0cd866116962d8422b84a7049a0f44386847f027631e4036404d91f216dc48185728077001447e800b005623e43728b11005a2bf40108a8b0fc223b442a808d000a00ac47c86e5162200b457e802115161f84476800b11fa2d2c03986e5162200b457e802115161f84477845103ee13845c78b4b08ae079c3e58005117e00ac67388f9028608ec18482690aea23b447e823d0e02002c651876306f21d8401d818318f2019403186350c821ad428e80490226225c22481d70afe0132039c07300750236378803b169601ce00586e5005a23bc2288b1115fa07dc2708b8f08ae30ac2498b61094e0f44386823b061209a412681430aea11fc09d8ca318f201b667388f911f633e41d383d5062e15a2031cc79117e339c47c8049112e012c350822d0b3218ec32281d70d6a013428e404991f60e9c67c88fd114207fc6328048809b05e43d6875b078201b43fa404b897a044c28e402b800a124c0a18b8f0dca00b4477845116222bf40fb84e10476008454587e10612) (ReplayFast.packedGroup 6 0xae5b083ed05fa00ac45f83ed11de01fc0118031004d00ae37288ef00fe0114615845116222bf40fb84e1047611a4184826909261b54188824d028615d429d88d311a233e444f88150b161f2c47e8b4b0a0e08cc442804307a21c34206813b11fa328c01a8c790062106c27f880508ba00ac12f401d8ec6005c016853b11a6234445f802100160b4c00a83ed11de162c44f881b0892008c32e801c808b10543d786b2808723bc2c5804f004e189436688cc806322fc3e586cd00ca130c20a4027824623bc2c586a109a213643fb8790803b0dac3a087f70ff6183c1d886a10a9e1b343c68412802b1b9401688ef0b16227c3e580150891005e010802d11de162c0028c2b0dca2c4457e81f708a2138400582d311fa2e3c0a18ca311e62d8c49582690aea005c36c81ef1696230c0c988fb19f2007433f86810cf629d407080c108d2221422b824d128e1d8c0ae876105f631e400080270dca23bc2288b1115fa07dc270867f14ea11a422b82d3018203843b588850cf61a0467c88fb0db2162c61588fd194607d4310802301862de402780e507a21c34206813b00622a2c02186f5182e234c4278623100a083c12f825119ca1f9c16b838f1902169c23e83a903921ab2021cc2b0c422de41e8870d03ea19ec340867f19f2328c469884f0c46201410782510fce32041668c65094612a402d403183ee1384234845718561c34194803108fa0bf402140278a0e009c37a86ff182e1a4416e813b008a1dac67c88fb0f9623f423b869d091e18b446983fb116204b418c841b100a097c672838f083e0f243b280cb0b961bea022ca8b012a00f2013c8fd18f21b944a38c2b11de11445888afd03ee13842348457049a1dac4428cf9028615d4651802711fa23ec63c819302ba0bec615824d0ed633e40a185750f96328c23b869d11a6011423b819311f6057417d87610ec6251c3e5838f083e02143b2807d0a422024247812d07f6032a022cce507aa3194248804511f62ddc3ce805d033e06841378054808b133c1e88050804f2a2c14d870d081a04ec469804505fa106c402820f04be0944672838f0eca009a01ec09d0079009e013847d07ad009e477845115fa2c4404a8329003e180200ec02111fa23cc00b81ef118623ec0c9802d11de162c3e5800500160b4c2cd881b128e1d8c0ae876105f60004109802306d61d0400e88650bce1a8423a862d0d9a03bc3be878d0529008e0fa851705050076477858b06d61d0423884d90681005e01688ef00461a0433f88fd001623cc63c86e50ec6251c67c8c2b171e2c4457e81f708a213844958269151216ec12688ed028615d42cf8b630042162c6518b4b00321c34206813b008e1bd437f8c17004e1bd460b88ef0cfe2c4457e801914ea19ec3408cf915121f842c5845105a607d4310828301862de4027803100c6128c632801d076a32044028057002d009e34e8507082a123c2d684d511a622c4294841b0d5a201423e8026808f002c372802d171e2a242dd8c2b11de008c33f88f316222d8c57e8b4b00321c340fb845109c224ac134824d028615d4206813b0fc2129c53a867b0d0223f463c815d0ec6251c67c88ed0042162c00282d31946234c02f8c2b0e1a23bc2288b1115fa1f8425386810cfe33e42c581f50c420a0c5bc86dd009e213c3118805041e094402387e71162320424782cd0946319202fc69d0a0e011402f81d5039e19840008073006a211414b82fd0836201412f8ce5071e1b5c04287650fd61354300407391de162c36e804f091e16b43168369055a17dc22787d680c71bfc47687cb082a123c2d684d50f5e1e9c1b48563089e246c1dc405f91a619ec340867f19f223ec37284770f960b4c47e8ca30b7e10ec427821b0c46201410782510fce32041668c6500b601a403582fb052e0e14489825e80b717cc0f987cb0506030c36e848f0b5a22c41b482ad0616158c30b40458112020c045805f0cda14a412d83290089013e47788610c221342023c67f14ea1a044278373084900c6044808300be12a41fb832918ca188c23e8488804723f40058c790ec6251c0168b8f000a30ac3728b1115fa07dc477845109c224ac1348a890b7609343f088ed028615d45b188f30b16328c5a5881b094e008c37a86fd0dfe305c34882dd0276018c00c849f0a2e1444285862d0e82179402d402396c61b94477845116222bf454487e11696129c2c5889f0892206c2cd8c2b03ee138449582690b76093447681430aea23cc3e5807300f200642064021805a23bc2c5889f0f9600140058b8f0dca079c010807f0dc218cc2cd802300621b6400a804711fa05740ad82b10ec623ec17b881511de01fc3e58693009e10540c18761106216c2027c47711de162c44f88fd112a07ac10d880300dd011e5458c7919f2011c53a87d1082a01e2023cca30dca2c4457e81f711de1144270823b169605ac1348c2b03ce140c60b83530b16166c44f85890b06124c5b085ef06221a4448280fd02761f8425383d10d5a11f41da8805041e011c27c808c806323bc03f88ed0d2e021a011c89f0c66079c477858b0b3616242c188150dca01fc2498b1115fa07dc22884e104762d2c0b5826901fa1f2c6158ca30a7633e43f484f314ea11a422b824d010e1b643b1801516c2140c4428c1707a21a4420686ad027611f41da8805041e))) (q (ReplayFast.packedGroup 6 0x4c0bb86db0ec60714013868b169631e46728cf918562e3c2288b1115fa07dc270823b15121f8418482690b7609345b181430aea328c43b887109b217dc2f5852109a208042658a7500321a04427870d081a133c3ef8031082a1c1c012403191f2024c47687d308ee225400d873310be22440b380d510a60d92013c8ed0fa611dc286810909821104290822d082a1a844488064804b125c01d85d8803f065404b88fd0132102c179800f004500760028067005a0014049800b171e2a2400f885511da140447d8cf918f223bc47c858b19ca1b942dd8b63028611445888afd03ee138411d87e1061209a42ba847719462d2c3b1801d182e098c37a852310461ed41d088d3099222f4196401d8dca2c443f0845116c62d2c2538c2b03ee138411d830904d209340a1857519461a4416e813b004a1f7c6328491003a188c53a880504be09444198026805723bc47c858b113e23b43e9850111fa19fc1e080a7074a055c2d6836f00dd009e16487e6804b1a44126813b030e3424685868d06b20d6c42e88730352139a011c0970ec1008647e823d0ec1007e0058c2b0dca00b4002809315122e3c2dd88ed08ee140447e838f11de2bf442a809701320bb400f8765002e305c3488451162207dc270823b0fc20c24134824d028615d410e80a714ea1b5c0528a9f006e04ec2d382d7194623ec67c8c7907520e8c5a58b630a4e23cc615827b0079007e47e823d0ec100762558606802f1f4c1ba4005800a002c47e801711f20e3c4a3815d02b600741a782eb05620f3c47d82eb064e0c9404088c4803b23ec372802d11de23f400b88f9071e00144a387650ec6007409088bf0926002c10e8b1115fa07dc22884e104762e3c17285a7003e23b454587e1061209a40118b8f0dca00b4477845116222bf40fb84e1047623f40058005002e23e410e838f128e1d9400e87630242007c54587e1061209a447682e50b4e1f2c2998b4b08ae0082011cb6107da15441888c79028615d447c83a719ce30ac6518cf900461b9409084ff004331e40a1857511f20e9c47e82e5117e0e3c10e8ce718560b4c6518cf90092012c0eb81f50042008e04d87170c020092010c8f905ca1b9409082d70f2205fc1a5864d026a135c33f83e710a2030a00fc8bf0dca1d8c3e582d308ee1314349842d01fe21f412486d11146045c35b401d91f6050c5c786e5162200b457e81f711de1144270892b04d215d45b188f311fa005c47c838f000a251c3b2800b05ae30ac65182e5074e169c63c83a91696007c00582d311fa005c47c838f000a1b944a387650f96087423b80ff0ec600b4477818b169631e40a18b8f16222bf40fb845109c224ac13485750b3e2d8c67c88d111a6007413186f50c92148c12d83af00b100765c7800b005a001400b88fd11f20e3c37289470eca23cc5b18b1115fa07dc477845109c2167c495826918f2008c5a58cf90f960b5c17285a708ee21f4169821d01fe0e9c0a1857519ce30ac6518c170dae0f2401a801d03b206cc0728311030e008463284691142078c53a81d70cfe1fb41be87bd0ce614aa00fca8b0fc216ec253824d003e30ac1268ce719f201b41ea884d06fd007e615840d07a22ddc5bc801f036619bc2a386010779008e3728b8f001600b44778afd002e1d8c47e88f9071e00144a3876502862c440fb845109c224ac134857518f223b454485bb05a61f2c10e847701fe234c46887e103160e9c2cf8b63194633e40108c1704c61bd4324852304b60ebc5a58058804333e4615824d19ce2e3c0c3869118ca12442678039100a188c16e8b4b094d007647e88f905ca0e3c10e804d05961f6c14681a900b1005e002802d11de002c47e8021002e007445f807f0046102c2cb88ed0d2e021a011c3ed11fa1b943b1815d02b623ec17b802711de01fc018802b0d420ac4205858b113e1f2c11984810c8e141c0bf8681024221dc43884d90c4a13442278035057e1d842d8804511ad007600b800b11fa05740ad82b10dca1d8c2058021005a23bc2c5800518562c4457e81f708a213845c78143194623cc5b1892b0b2e065413488ed1512230c2e9857508ee1f842dd81d503e216fc126804311de23b4372876308ee16fc54487cb05a6008c08388fb16961b94477845116222bf43f084a7032a23f40ae815b05621d8c20587cb1856328c17b85af07c60edc1f08ce518f20824023867f01521c34206813b08361f7c4028cf9085e24cc469801c808f11dc477858b11fa11c41b587410b4e219426c860d0d4215cc3668145032e0da41f2404391f633e417b85af07c60edc1f082c719ca31e45a582090cfe129c054870d081a04ec20d87df100a10bc49988d3003900ae47786e50d420bdc158840b0b160b4c0fa80230e82134433f839910ce136441280e10186070c09083a301ce2144072817f07e20f740c78879011e014a013c8ef00fe23b404380010dfa02aa00ecce5194630ac386841b100a10bc477867b0d0223f442784c70852098444a840f087e30ac38682cd056631943568361182d005e0108005005a23bc00582d311fa2e3c3728017117e01fc40a853b0fd2021c3b1801d0cfe29d407080c10ed600ac3728763002e00b4477807f0a761fa4043889f102a22fc010858b000a002c16988fd009600c43508027006a008c139850702fe18d431d846f0c11) (q (ReplayFast.packedGroup 6 0x17ec00288fb054e23e447785fb00fe162c44f8016800b2a2c2a883110ae2160453a80190ef600141f9800f1696001a00cc093003d005e45f88ef0d261b4426287cf123a053c08982490d4211ac26880c90a91004e00088fb054e23e40168003113e21540098123117e225a009c8ed0d260a9c47c88ef00fe162c47e83ab047217ec31384c50a7622fc3e7855d015a1fa436884b08007000447d82a711f223f43728b11005a2bf40fb88ef08a213840058b8f11e6167c42a82650006048c17c8305002605740f7866116960dc42e986f10cea006c0ef88f311f623f40ae82fb00ea0be433081ef08121b945888afd03ee23bc22884e1125609a45b182a719ca33e411c849505a6050c6518c170eba1a0c00b8311119e0064007848307a2221453a80b9015e0964138826b01bd004e00088fb0006048c01688ef054e23e42c5889f11da004c43388d1084e19443df88690e161c5435f88970cf605c43b18559009e163c1b4831302fe155c20c401382862e3c3728b11005a2bf40fb88ef08a213844958269151216ec2b887e111da23f400088fb04722d8c47982a711f2162c6728cf9092a002c1698ca3182e233c009867f09da00841cc875d0ec6118c3e781570dee003c241801707a22d2c2534021805a23bc009867f11fa000447d82390006048c15388f90b16002c169841706d6087c3f783708037159c32840199a1200a4191802f0641005e1c485e1055e1e72009cb8f0dca2c440168afd03ee23bc22884e1125609a454485bb182e233c0a1857111da23f400088fb047221540018b63054e23e42c5889f19ca33e424a800b05a6328c53a801707322184432875d18f21f3c00989050836003c09d88051a12342c34688330fbe094442e835b10e61f9c0d48c8105662d2c120401794ea2e3c3728b11005a2bf40fb88ef08a213844958269151216ec60b88cf028615c447688fd000223ec11c826500060be4182812316c60a9c47c858b19ca33e424a800b05a6328c4348417043e1c6c3b18371000a1d74007874f0675004e241829b15422a7c41d848b0e9e157c1b4809b0d9a052c1b288aa800721545c786e5162200b457e81f711de1144270892b04d22d8c00088fb054e23e42c58ce511fa0eac67c8239092a002c1698143194608bc2fd862700061b640498b4b00262d2c04988fd11f623bc15388f90b16008c0108c1703c2094c00b401395161f842dd84a70ae2004c2758559003e1b942dd8b1115fa07dc477845109c224ac1348a7508f60fcc5b188f30b1600143c38007001d004e0a186e516222bf40fb88ef08a2138449582690ae223cc47d82a711f2162c6728cf911fa08e424a82d31946305c01088cf0cfe118c10080330c26097401f80e307a2161c012400391da23f400588fb11e600041d588550472189c15388f9005a23bc2fd822f04ca162c44f800309d6078437a82530ab2005c182801b044e109c38888a50b5a006425b400382862e3c3728b11005a2bf40fb88ef08a213844958269151216ec2b888fd001623ec47980010756215447687cf0472189c15388f90bf608bc1328b630b16227c6728cf9092a0b4c6518c17119e000c280892f060a071c0e28213044e1c6c01588a514ea2344469802711da23bc2aa876b0b0e0ee4035860f00ee13440d880350025009e007848305362a7c07580a502c6097417f80910e9e223c0a54003982e23f400588fb00020eac42a88ed0f9e08e431382a711f200b447785fb045e162c44f8b8f11a2234c00186e516222bf40fb88ef08a213844958269151216ec60b88cf028615c44768b6311f60a9c47c858b113e339467c88fd047212541698ca309da13ec27e8a750b5a0bfc20b821f0e3600140078483053620ec24588530a59000e001867f07820e940ab84a480072e3c3728b11005a2bf40fb88ef08a213844958269151216ec46781430ae223f400588fb11e600041d5885511da1f3c11c8627054e23e42fd8b630b16339467c849505a6328c001800f09062d2c05440258906003a011c8ef11f2162c33f836b0a2e181c47c40218dca2c4457e81f711de1144270892b04d2050c341809316c623cc47d82a711f20b4c53a8469110a236c467801d003f038c49280c0803b23ec47e840901260e2c1ca88ef054e23e42c58ce519f212541698ca3000a003c24183d1080606cc16d879d05860a1a00cc4970dbd005e47c86b9113e005c4118719084e1b042d682b90bb1005e47c84fb0da216b4316848f093a04b41fd8715115a1b0415f87608027010405e400391da155400283b90006028a007cc79120a106c09d8280800b23bc3b5858700d6183c26881db050500060028067001600b44778005003a23cc47d83f5003e23e444f8195012e23f404c80cd012623b43e984770a02008401180010026084c00781770db61d8c0e2801900c20e3401386e5001600b44778005003a23cc47d83f5003e33946518c2b01262a245c785bb11da11dc2808019002e305c348845116222bf40fb84e104761f841848269049a050c2ba8b6311fa02642058097060600840118b4b094e0b7409d87df042623e4007802b14ea33e401240278f1e18b42d68591025a1104221827d0772036c1b64019800a024c47686e5005a23bc280801d11e6065447d83f50016007c47c88fd0816033404b8099060600840118213001e) (ReplayFast.packedGroup 4 0x60004478400391aa23d2000c00d11aa00b4477800b11fa000c066840b000208e416988fb054e0eac2e7823705ee22bc47c826507320e541c587630ec2066c44f82b1060a01a400883b700ee001403f88bf000e004403b88fb05ee068c24683390446230a003c3ed000e00242fc867f0b021fa40374005801623f4001800111f608dc11c840b0ec201a40c18265060a0a9c47c889f0ec6173c1cc802d11de033416988f30046001422c82530ab216b405f81e708cd001647e840b047223ec4578265046e1d84182819b056201c41fa82a711f2227c2e7839905ee0b4c44a82ff082e087c38d80048013039c07280cf0ede0fc40044007917e0fb447686930f9e02b41c1400582c623ec33e88a5024a0892001c001005a002c5c78003002621540028855000223f400980930db21b9447d82a711f200b4477800300fe162c44f8b1115fa07dc22884e10476002c1698b8f02861d8c29d8b4b02461fa403d816b0bf616e41348a7508d2115c2b88017151611ec1c383f30032007460b82530ab21f2c00a853303ce24a2002c6e516222bf40fb88ef08a2138411d884304d22d8404986d911f60a9c47c807f0926162c67288fd19f212541698143194614ec09187e90b8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808044008848000000480000000000000000000044020000010080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808044008848000000480000000000000000000044020000010080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808044008848000000480000000000000000000044020000010080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 77, 86, 90, 175, 178, 207, 210, 215, 219, 230, 234, 243, 251] 0x808044008848000000480000000000000000000044020000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
