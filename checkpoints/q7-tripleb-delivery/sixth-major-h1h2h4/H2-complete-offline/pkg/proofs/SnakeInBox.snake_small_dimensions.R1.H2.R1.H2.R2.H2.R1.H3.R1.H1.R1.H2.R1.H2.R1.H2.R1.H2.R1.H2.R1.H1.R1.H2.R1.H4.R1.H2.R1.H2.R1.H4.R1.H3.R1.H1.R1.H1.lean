import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d21a432849) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xba56d236)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf3de0258)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd9dac248)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10d613266)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xca58d240)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44e88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x101dfc260)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe5dc4250)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17e2ec578ab)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x117e2826c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc357f23c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023f470881)) (.fork (leaf 0x19224444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xfb5ef3dc)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe05b924c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x111e1c436)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1cc31853) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd259d338)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16625c49883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10760740c)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12a824)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb255d2b8)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11fe38270)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846f8d9)) (.fork (leaf 0xda1ac3182b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbf57723a)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x12622c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf7de825a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf21d439855) (leaf 0x144e82286))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdcdb2362)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021c436851) (leaf 0x140850))) (.fork (.fork (leaf 0x104147) (leaf 0xce595242)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x14620c11803)) (.fork (leaf 0x12223c46889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x131832)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e43b859) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe7dc838e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11be3026e)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da39471865)) (.fork (leaf 0xfa1b43584d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x4f01e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfedf63ea)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe2dbe37a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ba3544e895)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x114e22442)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61cc31853) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd5da4346)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10a60d418)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x104a07) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12b8a6)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xb6565234)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13a844)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(filled h 14 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6b85f)) (.fork (leaf 0xde1b435863) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbd5732e4)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2022043c861) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdbdb035e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x20230440841)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10e615266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea394628a5)) (.fork (leaf 0xde19c2782f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x121812)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4888f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x102dfe3fa)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e634c59873)) (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0x14685c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1378be)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d2394718c5)) (.fork (leaf 0xe21b43584d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc4d82302)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x5)) (.fork (leaf 0x11e23445883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xfcdf225c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12781e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x17a2b44e88d)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee39c71867)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd45a1246)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x13a2540e815)) (.fork (leaf 0x1aa2644a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10960b414)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xeddd4254)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb4561234)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x121e3c272)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc157b2f4)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x18624c41803) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12e82c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23a472869)) (.fork (leaf 0xea1cc32855) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdf5b724c)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xda1ac32863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b3))) (.fork (.fork (leaf 0xd219431845) (leaf 0x110e1a432)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3a4738e3)) (.fork (leaf 0xee1d439853) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x122894)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x15222414809)) (.fork (leaf 0x16228448889) (leaf 0x151872))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x105e04406)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e42c839) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x103153) (leaf 0xe9dcc252)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738e3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11de34270)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 4 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1da3a4728c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x103145) (leaf 0xc8589310)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x72064)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xffdf83ee)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21dc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe45c124e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da394568a5)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1368bc)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e61ec39833) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd7da8248)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae2644b893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1338b6)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021f42e83d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf1ddc256)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb8569236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x125643484)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x128649276))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbc5712e0)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2022043e879) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239c728a9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdb5af24a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10de14266)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xcb58f240)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2444788b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1025fd3f8)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe65c5388)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17e2ec5b8b3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x118e2a26c)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc3d802fe)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023c470881)) (.fork (leaf 0x19226444809) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xfbdf03de)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21d42a835) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023f44087d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x11361f26a)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61d439853) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x123816)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x152874))) (.fork (.fork (leaf 0x10aa13) (leaf 0x108e0a264)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xecdd2254)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb355f2bc)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1398c2)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61bc35863) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc05792f0)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x18622c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf8dea25a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d439865) (leaf 0x145683286))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12681c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b22644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110619430)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x10c147) (leaf 0xcf597242)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12222408809)) (.fork (leaf 0x14224446889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x105603262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e43a859) (leaf 0x14785e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1298a2)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c728e3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x138840)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340880d) (leaf 0x1ca38c628a5)) (.fork (leaf 0xe21bc35867) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x5b036)) (.fork (leaf 0x19a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xff5f73ec)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x2023c4768b1)) (.fork (leaf 0xf21dc39867) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe35bf37c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1be35c4f897)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x115623444)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf61cc29833) (leaf 0x13f677282))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x124818)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x154878))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ae0e41a)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021f43a86d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf0dda256)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x10a13d) (leaf 0x11b806)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x124e42274)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 38, 70] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1b43582b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x11d80a)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x20220438841) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12d8aa)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23a473869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x143856))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdc5b1360)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xda19426845)) (.fork (leaf 0x1422644b889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x134838)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021c437869) (leaf 0x13866927e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xcd593242)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x11620c05803)) (.fork (leaf 0x13e23c4580f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1035ff3fc)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e43b875) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe75c738c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ba36c668cb)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xda1ac3284d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11f88e)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x7)) (.fork (leaf 0x19623c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfe5f525e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe25bd24e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3345688d)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x114621440)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e61dc39863) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd55a3246)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2744a893) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x109e0c416)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x102a03) (leaf 0x149862))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeedd63aa)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb5563234)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x122e3e272)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce39471863)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x11e88c)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13224444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x109159) (leaf 0xfadee25c)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d239464869)) (.fork (leaf 0x1ea1d439865) (leaf 0x146685286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdfdb824c)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xee1cc33863)) (.fork (leaf 0x1ba2844e81d) (leaf 0x2b7))) (.fork (.fork (leaf 0xea19431845) (leaf 0x11161b434)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61d439853) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xba1340e80d)) (.fork (leaf 0x12e25449883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x106e06262)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xeadce252)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb155b2b4)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11ee36270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xde1ac3384f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x109145) (leaf 0x120890)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7506a)) (.fork (leaf 0x15a2744888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x130830)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfe1dc39837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x128820)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1622bc568ab)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x11762726c)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61cc31833) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd8daa248)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10ce12266)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021fc3d877) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12c828)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb956b236)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x126645274)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d21a432829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbbd702de)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2022043f861) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf45e1258)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12589a)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10d613424)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcad8e240)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744680d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1025fd260)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xfe1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17a2ec5a8b3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x11862926c)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639471863)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc357f2fc)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e470881)) (.fork (leaf 0x15226444809) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xfbdf025c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe05b9370)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e440879)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219422825) (leaf 0x13583a)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de39c718c7)) (.fork (leaf 0x1e61d439863) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd2d9e33a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1a625c49883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1328b4)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12a8a4)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb2d5e2ba)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x139842)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023846c8a1)) (.fork (leaf 0xf61b43582b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbfd782ee)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14622c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf85e925a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a473869)) (.fork (leaf 0xf21d439835) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdd5b324a)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1cc2a853)) (.fork (leaf 0x1422644a889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110619268)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021c434851) (leaf 0x1408d0))) (.fork (.fork (leaf 0x107147) (leaf 0xced96242)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x18620c21803)) (.fork (leaf 0x14224447889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x10815d) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021e43a869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x129822)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be36c6b8d3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11c63126e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1da1b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc758723e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x5602c)) (.fork (leaf 0x15a2444688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xff5f725e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de39c5786f)) (.fork (leaf 0x108175) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe35bf24e)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3545a895)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11562326a)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec39863) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd65a5348)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10ae0e264)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021f43d83d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf05d9256)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0xb6d66234)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13a8c4)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xbdd742e6)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x20220438861) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12d82a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdc5b124a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xba15426845)) (.fork (leaf 0x13225c4a889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615428)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea39452865)) (.fork (leaf 0x108a0f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x121892)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e27c4788b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x108177) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe75c7250)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c6b8c7)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11a62d26e)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d2394718a5)) (.fork (leaf 0xfa1b435865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11f80e)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x85)) (.fork (leaf 0x19623445883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12f82e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3945686d)) (.fork (leaf 0xea1942a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12789e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ba3344e88d)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11462126a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce38c638a7)) (.fork (leaf 0xee1cc31853) (leaf 0x13d673282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd4da2246)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0xea1541a815)) (.fork (leaf 0x16a2744a893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x109e0c264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb4d62234)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12263d272)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x11e80c)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023fc778bf)) (.fork (leaf 0x18628c41803) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x12e8ac)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23a472869)) (.fork (leaf 0xea1cc32835) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdf5b736c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xea1cc32863)) (.fork (leaf 0x1ba2844e88d) (leaf 0x2b5))) (.fork (.fork (leaf 0xd219431825) (leaf 0x11161b268)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19222424809)) (.fork (leaf 0x340580a012223846010) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x106605262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xea5cd252)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb0d5a2b2)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11e635270)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1bc35867) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x107145) (leaf 0x120810)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x73066)) (.fork (leaf 0x19a2b44688b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1005f93f0)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xfe1dc39867) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de39c578a7)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x116e2626c)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61cc31853) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd85a9248)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10c611266)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf25dd256)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb8d6a236)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x125e44274)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c6b89f)) (.fork (leaf 0x102169) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbcd722e2)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x2022043e861) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf55e3258)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d239c72869)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdbdb024a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da39462865)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcbd9031e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2444788b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x102dfe260)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e638c59873)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe6dc6250)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba354668c5)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x13783e)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21b435865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc4581300)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x20238460881)) (.fork (leaf 0x1922a444809) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xfc5f13e0)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe0dba372)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc4087f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x113e2026a)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee39c718a7)) (.fork (leaf 0xf61dc39853) (leaf 0x141852))) (.fork (.fork (leaf 0xd214424809) (leaf 0x123896)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xba1540e815)) (.fork (leaf 0x16a2644a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10960b264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xed5d3254)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11a804)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12163b272)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc0d7a2f2)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14624c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf95eb25a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1d439835) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdedb624c)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x20238440861)) (.fork (leaf 0x1b22844c889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x110e1a268)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xee1d439863) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x122814)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1322240c809)) (.fork (leaf 0x16224446889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x105e04262)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021e434859) (leaf 0x1478de))) (.fork (.fork (leaf 0x101153) (leaf 0xe95cb252)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc728e3)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1388c0)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca38c52865)) (.fork (leaf 0xe21bc3584f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x102145) (leaf 0xc7d8830e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x6a054)) (.fork (leaf 0x15a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xffdf825e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x2023c4748b1)) (.fork (leaf 0xf21dc39837) (leaf 0x14585a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe3dc037e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee35c5b897)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13683c)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61ec39853) (leaf 0x142854))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x124898)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2744a815) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x133836)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021f43683d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf15db256)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb7d68236)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x125643274)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 22 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf61b435863) (leaf 0x13c848))) (.fork (.fork (leaf 0x10210418821) (leaf 0x11d88a)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023e47b8d9)) (.fork (leaf 0x20220430841) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf75e725a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21d439865) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdcdb224a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1942a845)) (.fork (leaf 0x1722644b889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1348b8)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021c437851) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x101147) (leaf 0xcdd94242)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4780f) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x103e003fe)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e43b869) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe7dc8250)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b235c6a8d3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11b62f26e)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da394718c5)) (.fork (leaf 0x1da1b435865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc658523e)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x87)) (.fork (leaf 0x1962ac45883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xfedf625e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ea1d432835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe2dbe24e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x17e2bc4f88f)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x114e2226a)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e61dc39853) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd5da4246)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2744c895) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10a60d264)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x10317b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12b826)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb5d64234)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12363f272)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc2d7e23c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15224444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfb5ef25c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239454869)) (.fork (leaf 0xea1cc2a835) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdfdb836e)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf61cc35863)) (.fork (leaf 0x1ba2744681d) (leaf 0x2b9))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c244)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x13a2340e80d)) (.fork (leaf 0x16625449883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x107607262)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xeb5cf252)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb1d5c2b6)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11f637270)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3a472865)) (.fork (leaf 0xde1ac3382f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x10c145) (leaf 0xc9d8c240)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x79072)) (.fork (leaf 0x19a2b44888d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1308b0)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0xee1cc33837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x17a2ec568ab)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11762744c)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61cc29833) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd95ab248)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ce12422)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c8a8)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb9d6c236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x126e46274)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x134226bc7e70fbe252a26ac2cd059e0dda269c4af0f1a13463d8837c899f24d425f84cd811e06fa265c66313761972264c935127e120402b81be898f03d407b837a896723cc4728488896324d40e4897b038912be49b878906461e32256c2c705860dda255c2cb05920dda253c4450845128e1ae8363093b1d3c3ec449b85460aa41bd44999b2e369a1dfc3bf17dd12561df8bec891f0efc5f54471877e2fa2229c3bf17cd0e8e1d18b0888a30e8c583444f87462c12226c3a3160510be1d18b00874f0e9c57d442d874e2be2215c3a715ed109e1d38af4882b0e9c57943ab87562b7a207c3ab15b910361d58ada88070eac56c440187562b5a1ffc00b159d0eee1dd8a7e87fb0eec53e43fb877629ea1fcc3bb14f10eb61d68a5e87670ecc52743ed876629321dac3b514810ea61da8a3e874b28c41d283a914450f9e1d28a1e849b24b41264235925208d20a4c92d02910f9638b893887c717dc33043e18cca17ac31c43df92721c44441885287931c444418736878f03ac49843c198021c8c60143bf97c600045f243bd8a8618ea028c27b00a20a0a1dbc9330c7226a431b43b194ae29641d7c577010e24da1d5cad307062b521d3caef15e2051e3018605126a051c49d43a395fa0e1c57f43a1957e2af44b98a9480172a0c00583b907762ae41d08a6f14fe2a3c00583bb075a2ae41d08abb15422a8c54a8a8b14fa0ef453643a195562aa4532896f14cd002e1df83c107762a041dc8a73076e298c1d98a5507620e8c1d383ab075e0e840058da51b462792005c00b13e50e861d08a00875f0ebc50543ab875628621d3c3a714510e8e1d18a3887630ec452343c195062a4a1dfc3bb07720eb45528aa7152a2a0c5478a7f14e20ef652f8a5712d229621d2c3a5141a0dfc50743a5874a28421ddca75070a29da1dcc3ad076e29821d6c3b907760eb41d483a5146628d45168a21144628745088207141d0eee1da8a4287730ecc52843b7876e0ed41d88a44876f0ecc52943b59476000c51e43b394920e0452543b187460eb451b43a3874e0e8c51343a787560e9c50b43ab875e0eac50443af875e0ec46d18da113c50ec600589f0875f0e844ff43ad87460ea451243a3874e0e8c50a43a787560e9c50343ab87560eb46d08d9f13c10eb600589ee87570e844fe43a987460e9450943a3874e0e8c50243a7874e0ea46cf8d9d13bd0ea600589ec874f0e844fd43a58746280c1d283a71b3636644ed43a7801627a21d2c3a113ed0e8e1d183a51b3a366c4ee43a5801627aa1d1c9f9074324b44fa400b9252279a004c009134e002a1cfc009134a002a1cec0091346002a1cdc0091342002a1ccc009132e002a003c0091312002a002c00512b6001a1c3c00512b2001a1c2c00512ae001a001c00512aa001a000c00112a6000a1c1c00112a2000a1c0c001129e000a1bfc001129a000a1bec92f1256251a1bdc92d125225121bcc92b125e250a1bbc929125a25021b9c00b124200221b8c91d00150dbe48d800a86db2464005436b9226002a1b4c91100150d9e487800a86af22dc00543539026002a1a8c735000d0c96398800686471cbc00343218e5a001a18fc729000d0bde392800685b31c0400142d38dfe000a146c6fd00050a2637d800284eb1be400542718dee002a134c6f50015099e30b800684cb185400342638c26001a130c60f000d097e306800684bb182c003425b8c12001a12cc607000d095e2f0800284a7177400142458b2e001a11fc595000d08ee2c9800684671644003422f8b1e001a116c58d000d08ae2c58006844f158c00142258ac2000a10ec55f0005086e2ae80028433156400342178aae001a10ac555000d084e2a98006841f1544003420d8a5e000a105c52d000508262958002840f14a40014203800e149c00241fb800e149400241db800e148c00241b5800e148400241b3800e147400241b18006146c00041af8006146400041998006145400041818006144c000417d80061444000416b8012143c005415d8012142c005415b8012140c005415989fe00220abc4f70011055627a800882a713cc004415189b200220a7c4d50011052e269800882771344004413388a20022098c371001104be1b78008825b0da4004412b86ce0022094c2690009049e1338004824b0994002411f84c6001208ec2610009046e12f800482330974002411784b6001208ac2590009044e12b800482230874000410f84360002086c2190001040610b8000819f085400040cb84260002064c20d0011031e1058008818b082400440bb840e002205cc15d0009028e0ac80048143055c002409f82a6001204ec1510009026e0a780048133047c0004097823a000204ac11b0001024e08c800080ff045c000406f81460012036c0a1000901ae04f800480d30274002406781360012032c0990009018604b800480bf0254002405d8126001202dc06f00010166036800080af01ac000405580d20002029c0610009014602d8004809f0164002403b80ae001201cc055000900ae0278004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x245a446c009123d2226465893e909b213449c487791a624fa435c8cf127d16f6466893e81d303a449840e781ce24c2241c483127d16ee2dd89308b6f0e042b244a18b6e24c2206c5bd12610fbe004850087d30fa41f7894887f724e445484a10d8d0ed620683fb158e0e8455e8abf159217245558aaf15322a0c1da43fb87f621ac1fd8a83076a2a6c54283f90ef20ec41f683a90f720f9c50d895f143921ae54a8a9915060ed2431cbb90e4a2eda430cca10c7a328a42dc6b913821af2329c6cd0ca5216605980b106ed213e36585750b4d212e3e989cd0fb1145e59e866d167d145628a89388073014c01c851681db03b449843e38cca0f8a12cc4cb04b219a41be47b98f7228ba3c2c7851ad521263c28d6887f70fec55a43b18762296a3bcc77914d1211e62882ab18a51ab65c686ad171d211665087b31945202637688090b6a03a2421c08f107f201c498483b8fde192c3ea873b06f120de3ea828d0da520c6002837a90572f243768bc6904f2e6c5ce8b8d171e2e044c38b788d471a8c49a48258dd21ada411c6c90d71204e0a283d890230a0c4ae827e8ffb24f41c687f3887e106a3e2c1430dc624d23e1c35d0e5d1efe26b87d88f7b1ebc3d5894a89b7136c49f475d926a072c0e345778b0a16da298c577127d142e1d5867687ff0c4c3d9893687ab153c14d43b987aa24ea1d6c37f0a610eae2858932874f1d743ac83788747314415c8c5280171ef43df83a3074e0ecc57683ab00162a0c1d68a8b07fe0e8454e400b87fe0e841dc8aa1156e002c56847bf8f062c5a3decb191651103e3c18b148767103c3de83fb156e0ecc1dc8aa28f7b2b341fd8ab315522aac5658abf12ea2af21fdc3b3153e2a0c1dac3a5150d0ece1d283ad15190e961fd87bd0f7e0ecc1da87b907491efe1d88a5c8f7b1de453547b98f7224c4516854f14551ee6515804d14591ede5ea800717ad1e46607800518211e2666b880919a91e1e49989391a7622ac69e47859272359c2508d6487fb361c1cf8d888777363c0048d9087730eb454883bb0ef20ee453743ad87fa1e141d883ac8f0b1de4536478392662c2c3118b0c8783300c60083c1049624ea3c0c1cf03461dfe04087e9126d06fe0df89348ef329940488a668ee72af455f85db0baa0df23b0c5370b451d5e49f875b0e4d1d5638987908e9314f431d47478bee197a350c14701221a840df465d9272214c4e4885484b3196412c865c8e8b24d409e86b08393072449a474180de01ac0d0473f927a10f42114735894224e2243c487127d1cce49887318dd216da397c49b06f6010428746358c6a24ca396c047052d128647184a1127d1cae2e1837c8dff072c0e681d106f60aec37f89488e53061c0c483768e4f237c40b88d28e4b1b44499471b822a0dea38bc42908622522388c94903f2072c0e2470f8d9a24ca383c4a503a2068a380c143037d1bfe21482bd05051bf60c480708df707340c38123034d1be61cb839506ed1bde14d829f12c2203c49846f5926e1e344e4878e8b7324c42dc822d0b6d1bce24d827c8da71e2449b46c7909e24e22f0c7a70bc21e72358c1cd038d1a5e0df81c5013a17660e7837a8baf175c2ec894a8ba32214440887f11060df42e885d312951a3668e88871a3d19e624d829c8ad324dc1be856909a21e3a337c7c50f861f241be866f129519de0d08965034919ce20e893c8cb719e433b894a8a231dcc28846538c3e1a3c35c458f8d9a163a327c6cd0c361bb435d464d8e720de2325c7710e721f5230bc6cd0c2d190e37286890d79190636686b88c7b1f043dd837c8c2f186c37486ba8c2b2224447894a8c272d0c5ab4611971a074c5c7460f8f4e26d43d040ef81de24c2306c61b0d81182e49e8389087a17a2304c791126d181e10e825306f1181649e8389087e17a2301c7a7136e1e922f9c61f0bc7179c2f145ef8456154a2f4c41b127917966a7839b1aa1178611985188bbf347468f8895112e0df2078c93103fa03c22eec0f11261161e40384f481d724c44b680ea812302442c389308b7f31d4644459f99c20e64671458d9ae216322cbc715127116561c484808b27264c244459188860a622c7c61b0a2514b62968d7a8b1b14b46bc458b910221fc4a5458991f623d44a545778916260c240456390ee24ea2afc55f0b75158636685a48abf26bc2de455d91f61bbc48f425f926618d412f86328ab710f414d45598bda0df22abc4430535155624f818b090d14a624f848688972424294414d889605322a9c8ff09ea141411f837c8aa3186c36f86670cc11536333866b1295151649986430c9618d2297c7bd129514b66ba839d1aed14ae348868f06f114a630086a28a4b1db429245278d9a168a292c76b06f1148e32c89bd0cb5093612685218e4624ea28fc43d04960a6a28ec24506f9146e4998633137a18c228cc35106f9145e0a2843f02f1141e36685068a2b1c5446f884e89a7134c49b45138dd21aea288c77106f1143e14e899105311436344893e8a1717cc49c40918122162449a4509890a24fa283c7ef0b4514163ce831f0f45140e49a89030d4513fe0a283d089fb24d409c81c889f319cc33b84d089ef1c7c3ce44f58f4a272c3d144f391fe1d4c3ce44ef904a209c1bc44eb91fe24fa272c38909b712fc24044d98ffe20144a544c18982243449a44d18f5a) (ReplayFast.packedGroup 6 0x25961c78389127223842de495f815e253a4adc41d12fa108a4acc6e10d8a1aea4abc2231129255649b849f00f60bfa2aac555127d254e3728934832706540c9837687270e4c1c8837692a3205c49c494f8062058c22a4917810624da482c81f10420de2473c7eb069a24da471c2d305b221c246ec9370fca1b4a46cc61b0d921afa468c6270d6d233e67e8d12919b33f4687447199e2333423848cb994e32e245ec427192d22e663e8c96915b31f4648482b98ae31b21e0c3c1188120766168c408f6f30b462347918f6e1e42407cb93174d1fd65c98bac885f10bc5be478796ce2df23c2cb6717051e0e58f8b34873f0e7c5974711963e2cba36cc5f311ce32ea2f9c45311c632a2229c42711ba324a213c42711b231fa213c3ed11a231ba1f6c3ed119e31621f6c3c11056310a1e0c3c107da109c2298bf887830f0461743ed8be60fb44668bbe8be713c44658ba889e313b445e8b9489db10bc45c8b7e885f10bc40e8b68885f10bc4078b588933260c24b893509261c42217c4010f062d12200c39f085e2cc21cfc41508022c820b2c165104624ca016c37f008e00b21b2c38310421a3c2f942058db20e7c3fa88ad11de245a05bc205016d0c761b2831c847b0d9411e425189e20942203c4ed080d08de2768236874b0e9448243b1874a2abc1d88787158910561d2841509322ac22f2c5e50f0923ce479878491f7179447d494d91e623ea4a3cd1b1a55251668c8d2a9287346c69449419a3234a2497ccf71a1124b667b8d069257331424a4929993e32d2493cc9d1969249664f8cb292473274659492198ea322a48fcc4d18c524766278c649237113c61c43bf97660efa48ccbb5077d24565c58b9e92272e245cf491197162e82487cb5f16e5002e0058b4e920b2abc20a43a5920a0e945444905950a2a6a1ddcd7f077511466be83ba885b35fc6c1440f9afa360a1d9c3b316710f9e1d98b3680170ecc0058b3a876b0f9c59143b3920a103c228842d076a0ecc575490587ce2c9a47ec3e716490eee6c083ba8a5b35cc29647859ac61e1247dcd610f0921266af884891eb357442445e59a721792479cd370bc91ee669a87b88f1334cc3dc47799a621de224accd30929123e668848e8b3f333c2cf878919b5167e2cf8ce691cf3294471cc8f11bb31ec46ccc6b11a33154467cc3f10570f04615444f97fe113a226cbfd089910ae5fd842a8f232fdc21343c188a620ac3c88bf5078230123c8c791182520ae60e8c1e877f2f141df44039786100a1fccbc107f11ede5de83ec88a7233422987b7177620ac5e547b78f6e2f62466cba511972e4445ecb7b11732d9440ecb55101f2d043c1cb2d085f100458e441595860ec2200c7870f0610bc20a8ae5158210023c1c783161d1e1e5568499950a2a5a1d4ca1d07510ff650d83a8877712641dd83fd1b190eee1dd8d94893312643c383fd1b151e1e1dd8d928bcb17946a687871a8517962f28d568f731ee46a587871a811ee62f28d548ef31de46a487871a7d1de62f28d52892b12543c48cde892b167c675448f891e1e2466e448f8b3e33a2238c4710f123362238c59f19c9113e227847107823032238c7911835113e60e8c26889b113422783c11815113e3c88c18889b3074612442b885611341e08c08889b1e4460b442b983a308a213c42708560f04603442b8f223052213cc1d18410efe1df842710562f4a213c7b717c1100e24a840310562f42201c7b717bd0fe624783f910562f3a1fcc7b717b90fb623883ed10562f321f6c7b717b50f9e1f3844f076a2ba421543e78f062c4a1d8c3b1089a109c2018ae687631e0c58843a987f21de41d883ed07520f9c3dc438f871e24ec40e89388f8f35142228d468e37332c664871b19920d34665471b8fd624da1b1c80f06c624c237fc1cf0dfd087e000828300a21c6c10f466f8f8e19ba34bc69712691bf61c0808f0df904861c18161027e04823a3c6650e8d01c61c0807700e122de37486b68e9324cc3348748916b0e04053808f00e1178e1c185e28e4f0e0437e46b18e4e24fa2ebc93502721ac22e8c87f1102175c2e84565870215922aec8ff1276240c48284ff12690026004855c87c30f8449943c9800a0f22272c4e5127d106e20d893c8a031104004835b09ce1402244c5a5136216aa242c93f0912265424240eb81d603ba052c38501492296244893e8903120449f448b891624fa1e8c3d112751aae35589348d4f1a9c49a46a98d5224d2352c6a5126918ee31d893285ff0bfc49b470380021c0a1cdc39b11712146428893890e721cc49d487b90f624ea43ac8751275225e1ce89148e6f001439b487190e224ea43cc879127513ee1cf84fa8b330e142cc478f8f1e24da3c5c78b126d05260a38148912b000410f478d8f1a24da40ac3991029224e1c1812085fb0bf449b4301860224da181c303126d0c1e183893686eb0e641ba4305860a24da30cc3870c3122461c0807088ab0dfc016426b800a09aa1e9c3d312750f6e1ed893a87b30f6449d43d787ae24ea0afc38702bd10861cd845480c7000c031441d883a24f220fc4211279084620f893c8387070c49a41c5838a24d20e0c1c11269001e0038210838f071c49a4423884624f2429c8531271215642a89388c6f18dc49946318c6224ca31cc639126518ce319893290af215c49c488f873e))) (q (q (ReplayFast.packedGroup 6 0x11a423c8413081604c4449812312662a4c44989330d9a24cc175812f026625240a88a210c361aea175ca7f07560baa549c0bb13421bb4371875c81771a0434489350eba072c05d81a2952304bc0998948951f1bb40fe8a4f949e2682175c933127222ac42d861b0a36231c46086bb0a861b1c510823102a20a040968716826324cc03f813105d624e2098c1a1033e054404e8725018a2a2c4988717026204ac185837b10b6186c34486bb126a1bb40d5804101d12a3646485110c421ae2545c61b0a2529fe3b2884b06c6201c14c8a7f12622a1e0208a8695132524097812b06161d941bd884b100e0a640208930950b00cc1bd4503826a236449a42eb80fe051c47086810eca29ec46a881712761f140a18503126a160c468890485130bac20989330d9a24e4455885b075e24cc36689390106231c34488c5118224d45448147028624ec30d86bb0dd61b7c540885710f221d43228289150a297a544c689126a232446088c70d2213a4366847308d211e444983ab032e1b1c0e181c70dda25b435d89310c3e0a3440387d2950f045c1bd4a858a6e14aa540c9bd0b4e223c2e84a7f8dee212a175c3af05d624cc04185078a82141a53dc90311fe29ea53ec81711fe235246cc6e311b129ee49d8a6b12690bae22f847308d211e417582ef05060144092837b14f329ec3408689126a048c0e68135034a224c3148a2114f129ee49986cd10b529e639286ba80bf0f1c02f80e68a4b23fc29288d494ef24fc4fa876510d529d6480888894e723f41d98b4d169628643c1472b8b821caa538c19f0142068a537c0f901f6252209bc123026e224a536c8ab0421288637686e3038d27a624f82fe8f1724144ba457f926e15fc3c543fd92720ff468b8947147a27a2495c3fd13d123ce1fe88f28e371c6c495447194421c6c238477987fa1de22cfc71b0b3d23f63e388fc8f2327bc3c8442b93de10aa226c9ef0899246e4f7891a87cf1f1c1f343b58f8e0ed21d9c7c70765109e1d489ef0f8e109c64843c187521f1c4f783c0885f1f1c1d4842e89db1f1c1d484ec88a70ea44f787c708a50fb61d487c713de0fb4636439f87521f1c1cf44f187521f1c2788ba688031f1c1d48400882b1f1c1d4841487431f1c1d483a0921f002c48748bd8f8e27bc1d488bc929b0ff44a645e587fa179247dc3fd11f51ee61fe87b88f130ff43c4492f944224ba496ca211259123e38d848e892b1c6c663849489cf2884679443b944233d21afc4c308760d7c10084e707dd29ae0a1889294d324ec533c145038d29963088b9a94bb24cc3a4853d0cd22972531ca2f06ea2522530c7f9111d297e499863b14bb26e431a4a5b927a110c0b185e893631fa44d84a598dda1b8c49a818b0961295e5c681e9171d295612587a694a70aa4019828094a324fc34489031111293e3448934949b15f43d04a4b957e172455e4a49875617c40d346438d12190c37289bf0d6d291e3748662948b205c4b5885494870df438c85e0943b241450e837894831ec451fc22d0f4528f66928d270d1a34346884a3b8e260df251cc9330a6e1b5c3194a379a3a347c44c889b09b128d61d487c70802145c3094a338fd21f52518c27d145f0a941538948945b073c0e6872f1457126c121829e810b020c04286d294531cec3f287d4944f211c62f4a25908e316a511c52d11ea163450f466f910e0fdc49d435786ae19ba50ec93911be1c34363400b8f8e2c6450e800a944324f4676838f19dd1f1e57083ab15c50ff63e3893c875324cc1d4854307f9287e6c283ba943b0ed41d94a1b8a96264a50cc5171635285e21e83d0807f00fc0178454913b227c44e837c942b0cfc19b4a1386460bdc3d345bb8b76084c2504a118b8a171c4a549b18aea1b4a2bfc9b10c1115962bf8564941f24cc45485f10a351fee12388948b9b0d343fd89368b9717342e5894a85630ac41bd4a0d897e1232039c08b00e5282e03c88b4876319941be43a58a2e2d1a1d0c3a507420ec2504cc5b140f30c46224a059a3a227c68f499189a2183c27a871d1321280e268860e932315ec1be43b992760ee44c883d894031ec42bd87a293ff33fc68849fd8e3a0df2354cb6316d5096e354825b0d4527ee304823f0da527e6124879c93ef023405249f591fe131449d42338f4e08cc3ce49f38c4624ca4f8cc99195d01ce039889093df2fc41188bf293db10f421142498492225210bc633042e18e24f5cd151a490ffe1ff837a93d325343c4852d11ea103c2c6845093cf2dac5c0495b92b624f228ec9310b0a1e8c282851d0b7514d629a83ac93cb24c42e0857b0b75278e24f848293c315d436b85a293bf110c2f449a58d9a26924eec14710e1276e2e0856f0b4d276649c89330be222ac42a49d18d9218324e6c0ad015e0dda118c3e5046224da4dec7e30fe2162a4dbc1c312f207124dac37913360eb24d3c6c9134b186c36149a391be24fc39a818b090d268635b89bf0d7914e629c83ac9337189c3128378933317444b5853d0911265e49c894b0b162284429461f8c42187c1bc49938a760eb20a0c1411125263e4558932931b187c2f14989926e1c5446e49838fd215c42e086cd0b4d0c9642a83250d8d1fb63f087ed0b1525de40c881b06f125d6385870292e724cc36486230d8125be1bb8729024125ae441888506f925a649986230c81) (ReplayFast.packedGroup 6 0xec274845f08ee0544196805107060544288803b08be11cc234847908ee0214499835700fe0ef446089a10d721bb449c88df11b6235c1d58853114218ac0438303075e065c2d185ab038e1f8c13a86e71295021649986cd151624c404e80970832188c54d896d0d122314295864f126a06fc04881f5010a1e7204ec6cd0356027449d8893028e21d438f852b10b50cb61ab83830a2208c449c85250e1a0cb2292c30711ce1f54146832d8a56216a04ec8c510b501461968051046224cc1de408583ea0ba40964051865a0e0c27481510a2200ec26e84e308be11cc234847908ee0144499832d07060544288803b08be11dc459809d12720ef438a849b153d01464998a930cee021404e8051112606ac0a3893b14f6149443a871f0a55014604b841300a2257424d827e810b0e0c288850312662a4c3f2864b0a56235453d862312721ae438a808505d5140e49b830712ce0c02028c8930826106414180510dfe0dec49a811506220f4204ec45f08e611a423c86410a06235404e86c902461ae43118892813b04cc09189350cee240404e80b907b2106444946418d021a24414432d8076117c23b83e511be24e20a8c151118206640be832d12650f9649b834b01060c0a196c61f0c8105460a886810f9224ca0a8c19902fa25d401d84e908be11cc23c8477118a2324516815101061c8c49941518d1224d409989371452126c54f867702a2050c535843d082624cc17487d911ce09f4141803307ca22fc24d837b04860f5c14f811f065a0a0c3f587d8945b24cc0cc817d0c3e1b3429b8a2d0fd212242d1823b0d9a24e41de8a5f0e260864332837c945b021c1838231077925d6499861f0d9a1ae2459c93706960c1a3e4c19902fa29fa3e2c6e50d450d360258590810f24dc1a6898b0b46021c180472386960c2418183e5077b1f1449c42e986c6201c516893082a324ec096872302a21fa43ec41519166106437b412d927621ec4dd8874807713a401d89370eb60ef454e852b1452230434488c705d21374271847308d211e4519820d0f92024c03f83ab02460d5c49c885110aa126c35d83e5131e1bb4141841f038e1d74096843702a11f26274803b126e1d6c3f487d906c62a743448935118a231c174847308f222cc04b84191266185c4ba893109361f2437b4a9f875624e4428885507ca263c40848b3912629ac0a38135127621e443a849b11661c8c37b4a9d92661b3442d4a9b92661b3442d49b9808203aa45fc93911be205c3e24829826624d20a8c15112910d5e366893285d300ec49b875b05d222fc49c835700761fa449b4357905226e2174c933007624dc3f4847908e613a41ab807f012e06ac49d83bd007624dc3ad87d915361a4430f82e90d9a1aea54dc6cd10b52a661d7878c95132274543c00306f5140e03f809d0a0619da174c8c10d661b7c49c887f11020ba441c888f09b1293e49d8299053a111439188708f932a1c14c4357807624dc3ad87c9151223fc1ab803b0fd224da1abca9909d200ec49b875b0fb20d8c3ea847308f2224c0b086230832104c1de8689118214ac4ba8a290416126c5278299022e0dec015804104fe24c41f286e91516202c30484cb0d9e19941ab4a9991aa237c49c4a898f920ef4274803b11fe24dc3ad83ab12721ecc46f88d50d2214ac30f87e90faa182410488390d9a18ca53fc6c90c3e1ae2527c6f70fb1239634088e511a91f2649c893b007624dc3ad847308d211e453f83e50e2a293c449841308320f441ec811707ee0dec0018051113a239c3e485710de929fe49b88df0eb626e43f48936949f24ec274803b126e1d6c2398469024610f41e881170fd21f641b1872f107d26e649b87b30c110ef601d83bd127125d649a846908f2073432781c68f8b21444dc8856877b24dc38682e9926e237c3ad82e886231a2448088d485d324dc3d9857e851310f420f898f12661b1c1d581ab912629ac3e28a4e8267048c0e6867681df010407741318c3624ca05dc9370e1a237c304403b8266106414484dd09c6117c239846908f20c440998419088a04c414484e909ba138c22f847308d211e43b282e9007600d401589330d9a25d446386810d12231449a8437087a24ec30d864f0c2e1aec49886eb0dbe06ac03f83ab077a02ec0e389390c6618fc0a888a7073221e20d5c93b112624e40d08147035621e440489bd0fb125d6366885a85d30e0c4ba82e90d22216a174c76510760aa41744311862225d442d46d18e3e1c0a188c6810d121b4449a837b06220c2c21b89490176072c03f81a0873325241cc858a92eb1b34499413382620a2427484dd09c6117c239846908f204ca18dc81f063507d638f81f492db288435f8689104724d40e3896d03851c8602589308da3048c449809d034104ce0998932863b1fbc3ea431b8e7225d20fac72107a104ce54b81330d02208a099c1330da2067c049841e8267107c42d8689126a186c35d86ed118a1d9404b8093017628840df819f02a207340488a9915120074001861b02ba04cc15b8a7e826704cc54d893903e2150c0fa8a5f063a199431e831a95370b041744a8995122524097812b025a09f4015829895330dec08b812506261bdc3d14a978c46107a174c27d05d209fa549c6810d92216a175c1ef033d04ce160834b006609f2098c28909d21374271845f08e6)) (q (ReplayFast.packedGroup 6 0x9ea4d4c93b11061c7443a498f86ba0cda24ec7e90939262e38d892c82a7054c49943198632211449b49758ed212ac49b880712e31fa43ec496d926203b44b085dc80bb017403081a282a711d4233861b02a61b3441f48999956218e2738cbd0b3d20fe01080190d761ae437689c50d2e023449a477f8d9a22ca0a9c9950ed2186c58c893102a624c437286cd0d75054e5bc8ba3100e1f640a9877f126d019603580648fd70c5435b477f8fd21f62392c021003224d42ec808d136d172644c8d1e8207040c2e489308b5326dc49a459d80d601bc0d1445d821a0dda033c06700da068a1d8c5a7135216a21d2c66907610e0e01080190bb20294046883e862b1a1c342837882a734bc23a845d132a1dfc43187eb12e22a5418c8769109630a465b84771ab6119c1c18a95132a1da4425877f11ce117423a806f062a0b6c0d1815303d6034c140827b127a138c54843838fd21dfc63c859d0b42008400c8d6d16a20e0c67c8c8d16c6243c52b891310c60efc48d83b5150631a41d286e50c361aea1d2caab074229cc3c183a516ba2d6c5b78b6b170a0f945c08baf172e100c5d5844d07f230d42158c31189624742df89230e3624b44b64383926a17644b380a501220e0a032c06f00ca068c392883884cb09941be4971952a01b406681a292db33e461e8a27108e31146398c5b190a31c464c8c81195e32546608cab091e32f421d859f1a06139c48049678042007c00c89668fd7257418c87eb0fd231e24b3c5d90c550c6665083191945257655f8abd0206292c49847eb991a26543b4884b18520ed45418a5716c631a423a8b51196e10545398783074a2d745ad8b6f16d62e141f28b81175e2e5c2018bab089a0fe461a842b1862312c3f58c3d132a32dc3b4884b08ea119c23b8d5b108e30a452b8b6316a20ed454184150f060e945ad8b6b17022e5c5d583f9085630c46228c8d18d229cc5ae8b6f170a0f945d78403089a30d44878913077e246c625891d0b7e248c38d892f1ada316c6388c81192a32ac65e859f09ce34144804917804a0dda480c93919f233fc68b8947129a14b450f858d11ea28f43c448cb91da223a464c72511671aec4e286b8856b314c15a8c509127232c23848878c361b8c35f48398d761ae437689c503890c7618e864d8e761932414c93516ee1ab4413cb81172d1fae21d848f198232bc64c8c85144e31ca325c9b1126d18ae26389f68bb307342ec426b945e09aa1ecc2c5093e123208cc3d102320f622f0c9390bda1b1a2afc6650bea1982292c93f097e062c242444b889624d2290c7630ece0de228fc2c904461fea1f4c0f901f60fa42634473812e009c0b343e5973a209c5bb8b80875b1f943ad8a290c960de21ccc93b102e25ac43c43838abe24c21abc8ff0d610d261b1876510950cb629b83ac85271d6c144c7e90fa907be0f785128497092c290427f84fe262c13e40d5875e141c3f28916814f029c054837681a3239c3ec40518876340a01dc64b0faa1cec295403581aa0144274803500760e0c26e84e308be11cc23c8691118e1a0434488c511822324320883b0cee24d40e881cb09360344144826b126624c43668a8a8513126c14186f310522a1206ac85b0d9a24ca068c0d501a2067a135c4290e2e29bc1a4835906e9014601a803b0706117c23b83571266014449c83ab131e09ac1448691118e1b1c118850312ba2872144c35710b5014601a803b08be11dc02883e511be24e2028c93906ae216c274838306ae2a3401a805108be11e434888c70d12190441d849b051208c4408428987560d5c03f80930d8e229c144426b91be0f9201ac051007613a422f84770a4a18ac34488c1127200d4049807f06ae0eac499826b107222ac453828884d724cc1ab86c712ba0cb201ac47308be13a4028847708f211a401d862b1182232434083830d2220ec49c8689126a23142928a7904d611dc23c846908e613a401d845f00a2149431588c5118223244148689126a24e41bd80030fd6076c01a83af046208fc2b887c90afd00d601a8a6b0286106449986cd1516193c49881c705d2178424d80410a3d00d6344893510520dec00187eb127621fc44088b3006a18a449986cd0d761bac36f89bd15021f6445384d8806b0e0c348883b1126107c0a3849b03b620a41bd80030462102c01a87e909a21e4a01ac937131600d43668932806b1bcc01a802b0b56293c116824506c61e8a135c49b0732126c1d78301033e1fa42b887250fb21c8c1b1800306f60fd4135824312762014149862914b90a4e4498147149e0a4c20f898f14c2266449943998732104c499828304fe1b34480439987061a4441d849b0d1224d44498a6b028e24ec44388b3050609fc47387d906c6293c015837b04d60a4c20f4289926a1374271847308d211e4144841f127610dc327861b038e1d7435d81d10dd61b7c1cc495d8c4214dc31949018a86239c2d148b3931e24cc366861b0d761bac36f8a80905308c40898229023624dc2bf87e90fb21bdc2228419087a1e544ee88928fd722744b5893b14d6050c20c83d88f93262c1814723913a25ac49d814307711bfe2b8837c8c57216c366893287eb0fd4443893a80a30144292c8c7153506ae073897101d1065e048879c828305840a0415191ce1f94181409d81221e82043c3ab10990216251829c80a3) (ReplayFast.packedGroup 6 0x22c44464ad98cfa19fc1bc4ad7893607845174415882a0e845258aaa95ab24dc3f2860895a71b3435d48138e76204a2b1c563139621e2568c16102c61352567c5ed0cb90d0649f83890a49041608282bf06e90ce619c8340959b1b2c42d44e78d02216a227c3f9172e2eaa183c7e9089d01ae17f806b060d113e2ba8792880724bc27387c713de0ea42f98cbe87f324bc1fc43bf925e113a1d3c92f12222e1c1df8b9b12362ebc48f84030b7e167c4918c491316317c4a08c73074e24aa3c8c92f0f212b2e4978402923324bc48c4ac9925e0efa1e0c92f07810fb649783ec958f1fbc3ee4ac58e6a21da560c0b3008a1152550c93d0712107a02cc05500b206fa3fbc7f70a82168a54ccc4b144d2a4649f876511111aa65cd83e50d5a1aa2546c73511c2067a1fac3f50cde0dea1c7c38f127921ce26084bf10e525d6219865c921b25d44ea890c951333e467f4a7f8c3624ca4d6c433109914ce337853284cb085c132863889f7125c27d49758efa1dec426490d8efa1dec36348d9927621c44ea88728f1b19ec46c46799a42348c3468cfb11990e8e6288c5307460ac230ec8df14f911fe31d846f935a18e2134c6c50d9e252a088cab90a1504364998477021a188c30e860b151a24ea086c2c90ed224dc3f4893911be21ec486893d08ee25d416487690cf224dc3f4893911be21ec486846f021a013449e846508fe11dc088878d088a22c44578423086624dc46f84cb076e17b41d58ac114ba1b7413486db033e1ef454c478d85921da449b88df10f61fa402686790e8e1e341648937002e004426a87690002237c53f86cd09b228ca4bac93b13da10cc1db85ed0dfe1b3452e46ff8dfe24da486c6650f1b24dc3348aa1074913661048a5e8967199c33584d888df24e416489370ed2044423b846f08fe12cc3f485750f1a1ec42578975127a27b430584331266188c4864975927623fc40b88e4921b0e942f883b68a670fd45444399926619a42998a5e821b25d449e846508fe1da4164810d158a0d8c14b890d087a2a443ff8805126e1fa41cc8938958b0b2449b8017002213543f487690fb12b0e49d8a17087a027c1ed43dd887a0f7236ac4d114f615f427a4399926624ec47f8387126e237c40b839912761b7436b86db0daa29c42c583af158604b21ccca5d15420e62561c7950de92b0649b893911be2a8451d4a918c3624ca4bac10d12ea126c14e8363002e004426a8769059224dc3f487d8951b1da41648937000224e446f8a7f8a5629f24fec93709a615c453d46ff8dfe134a4bac97512710196032896780fa259a43dc9370f5a29fa1ccc39912d617dc4fe887a942f285c49d497580022a34295862712ea24ca546c017002213543b48477059224dc46f8a8d126a24f4232847f021a29f449d843d15220a5c49983630fb22b0436e86b895832a4c3c0497588de11fc4ba86cd107e24c2546c68914fa24ec546860a8cf311dc16489371582044408680170022135416489370ed211fc237893911be2ab440b8311093a0d8c403867912612b0649a8ac1126a1da4561881712712b0e18888df12712b0649d86050d1225a255dc49b0aad2ae60e881cb12912ade046896c8cf324d40fe867892eb005c00889748cf3012c39285d70cf12ad649a81cd156704f44114961853e258414d4ab18892012c14b4aad955a24ea557c5d90a152ab622484fe925f2ee436e8bb6876724bc1d9897f16650ece1d98b4a92ff2cf459f897f16552a9e49c85f10e2a2a964268aa393aa1b1a550c57109a52a7e10c837c953b1cd446f8302953724342f440c5833e03140d0419d930206721a2c445087a21e219dc337068a0cec4a44a918c52182a546c6e30c521ada341c113022e0c12094c129023e0c120a8c7e511ce054408e82fe8b2b19ec3408683126a24fc25f82c509d2165227fc93b097e13fa29ac73b0a692a1649f84ab13c527b61c489ec939f012c1ae82968b3b1e744e7879e80cf0dec2ec808100bb019c2ce805d01490e9e6428d251932345465789dd00a10a261d3828895031dac27b47b5908a32aa297c7b50a5d153e49986650bda18e2026c54f009a24c253fc7130afd29ee268837d0e3a1e9a2fcc96b0bf221d21a0c341129128ee49c88df12d6291445f85ed1475261e69087b8922b1b9435b4911922a24445c68b8f170a2de44c38b7694631f943ad87dc8477169411d85a286d31b1c1b48852925b1cd446f85248e371c5c518443b8e3610ea24ac495087510ae24a892c87f30fe421543e787ce2d2a497c3b3169910ee21d892e94ef10ec68246d989ce329c65f444f88e227bc1d487c70db1113622689ef089e30ea527c44d186d167e2268c3489cf167c273448f9986123a486c4451279131648684c512691b7636e89328727143c5274015802a0e4a4bac4d512e918ae010862a8f1706bc3c54a45948a24e250eca1d127123963ad88e488e705c42394a69897e29da50dc903126a23fc4fa8a689027187450d451f927612fc40943918722147a18dc771063505061c68140846b08c411a478391fa1e0a53cc7e90fb103b6498808d01d929ce47f8876864b24e446f832494d7240c4354a618716295e1c68376947b1a042de4a2d927e1be42414a1f91be24fa4d2c6e30d1226924fbc38b0ff52776660848e936f131443b439387261fea4d8c5410a86)))) (q (q (ReplayFast.packedGroup 6 0x32ba276cb6309da185458584f08a4b127c292478f8fca2b544d9878e976b02340d54bb3809a0f1a5d8c7b10f490afe55c82bf05752b5e49a88590286208a0efcad703be28ba5d7c021175b023434b4b49926a07f42674b3f8936143a589ca771201246616687fa889b24642264ac99592113248dc919123514b6564891a885b14b4216440f8a5a103a490cb1312412c5e5898c86962b2c4c64243e787ce2c5a1d9c3b3162d2b2e5d88aca93db2d2458a426b886209aa4a7c94f1265263659f893e8e430d8c403872105312436486893891df27b449e4015802200521a4c35d069118ae00f862a8f1706643c54641831a19020f8c6dd03e11e4605488ee8a731cec29c45638ac624ea2ffc685103617fc4c6442f885e1e42225c9350d0e160c371844a937324c407b89b893d732bc65589ea9757023c1bb4ba980ee22d25d3c04709a91f1649a85850f892d366578c8d193122561208894966b023c07346fd80f61bf2044c08916991fe63fc88ca89e313c43c84b0d84160de22d8c5b10dde16bc3de84f4820724c40818b0c8d871b8c33d86c280c306fc03081c6920f241c59a47f5972e1fd2076c0ed12612e96268896b0ae21e4a15dc2bb0bb12e866468c94972313444b58b9106f92e7e295861c973b0df400285d88e0b1c143c7492b9a1624ec49c8cf90d1a24aa59cc6130f09203e0ed8b38860f23c4183442f885e18444074b958a9619622c6c7890b192e4e24d828097231c743898736963b317458e4b518dca1af2504c6e30d6d053e0a78948909328245a84107957e041c55e458d8bca1de42968849085a16341dd410b957a04240854b7f96fe1e425c5c1fd01cd2e2637286b6970729dc68a4b7f96ba203a5becc29187a211c59d4215842a168a5bdcc4516cd2c1e5838611172d2dd623c845f033d2dce1c3837a8ebb24d40fb875c96d32ebc56543f59a3a0fd468f46bd8cf61b2c35e4b47968e2c525b3cc5b16390c26041830885770aec55c4b658e22184a5b0c18f03220dda2b2c6870ac926061228792838326040e04b5f8c262db25aec6130f0d2d6e424858c96b330cc6224b578f0e18525aac863186232ac6228c9516a7316c5a8cb1d190128965128b1c960f2db45834b4b80a2356c5a54b0796ee20a45c08b0687f32eac1fc4b4f8c262db45c04b4d80ea22425a5cd151a4a1e24511410b8216252219cc339145e0a025a2ca09163927ae215848f1257250402889eb12552d0e68e8b091a3d253e33285ed0c6d011602280a9129d2d062bd84f491df00c401648eb806211521a7c1ed069e13ea29ac5470a6920ae47788eb1295165e374882513861aea1fdc59707f50f061e0884710552cfe25b8b3d8926229259dc81d10552ce60d984d10af6161a13dc34304f506ae0d58930966f1bb432c4b358dd62232598c689110d2cbe046837a8b8714f42e18488965b0eac31c425987c60df42a48258925f073c4974b298e3a183a593cad915992c9649986650bd618ea591c72b091129363d88a4c964323e44a54b1f926619a429e8634842b08542d34a09987a30a44238a0895ff1fa42d14af389a215c437a4a89843a0de24c3c051130d2a0e2ec81c28c3b1d4c30e4a25987a30cc6228a2494cb072c0e449879a2a33fc6928d11130e288a2b2c56d0ac927be49c871315e51bfe43d86fe93c71b7441f49ab93ea12fc43b49858a960de20f2cb8d03ca2e3a497c08d039123d649f82c513c5173609e815e83d3122457681e90b9a169a017c02f130912be39a84ae8c971c3432547c78b0a24242ce46799276342c68886788be723d42c644718e9e201c53c43fd95fe29dc1fe8a88880726ac5328a8308050efe4d58a8314ca0efa1d4c9ab15062994497847113de0ea43e385f319710e9e4d58aff074d240657f8900946b29945418a3492572bfc495482b935620aa490c9ab124116fe4d585be884f26ac5418a65125e109a1e0ca8314ca0f02217ca8314ca10ba276ca8314ca13b2229c9ab14ca2a0c4978452873f2a0c1cf44f1950629942784401950610021d0ca830741184e5328612921f2994487400b94ca002c5af8b74917b26ac5328a83125e22f2296caff0a59163657f858c963b26ac6384b1794ca2d7258aca6516b52c4e4d58c72930b00f422a448b927e122c4c28482962324ec2fb88850ac52c3e0c6885a961b023407445cd8b9a09ea076c1f901fe03b21f6ca6513562a0c61e83ec94472bfc47d8a22961718445bb4b0987ea0e1444e425384a6095c36349d195b22742583cb9916c61e1a546ca8d160b237c04189368feb1fd41fc4a3d927e238451e4b038e2a2b52580c54b0cc52bfe57f893b1ada242c6b74aff9ada13146b749ab98ce1da463441e98b4e26ac2d541e583d207941bd4a6596a206345a9468b926a2de45c28a64831b1a2c0c6893495fb10dc55c4afb8dd224c257cc7d10f9a182257bc0511a292bd6576827a95e724e44418856850b0d2c1424af1927624e4441871d02592bbe3f487928c2b203c3c8431f863e24ec38e812d0f4e1ffc30a4aed8a8624ca575ca2f129210dc14f428580660a12574c8ad11252b9e49c888307790d465b1861116d6209a18fc31f06a204b23cfc7a113a61e7a381c3790a421c0a572c443052d2b8e221829695c317640e444159506105256fc59f18912b7653780ea894f10cc2534adb8dd6) (q (ReplayFast.packedGroup 6 0x1d7c06780490a4e13a4568860a809324ec3df838f0df21dd402483630d81202e49a818b10160e3c1c4846b0df224ec024832906c61b02405c4e90f7d0ca63be84d1009224d449c84f5012215ec2d4837d172207340e7800505560dec01f83290b211df649c85ed110a214a360c5cf0d822b8a2b2c56504991b0612682350acb08dc12745278a4e13a4238452788e2099c3f489390d9a170c004823108861d3c4038527126a062c272893b0c8615941c783bd11d223b44d184c1132217b442988a9115629b445081630c461be436086e10dde16c45d287bd09120ec440a85870a860ebc155809104fa0c9c39346c18d9a1aea2b2c939046225a4298895308a2130440589fc8a4f201c3a787e912721b342e182310dca16142b28527127208c41c489690a621b0426084bf12a6114444886fe8a4f24ec32184f50bfe242426884f70bda0de429b85270efa24341de838f12d11b0636086230bd1224644889388d8306343604915862a2452448c5ed04ba21323bac9090b0a1b942ce824b139e046e2c285bb121224e4500877480fb044c08d829a80bb01f402e447b83d611ea3bac96b159e1472133ca8712720e2449d839714ce04044e6838f09d208c41a1895f0df213541c0819100ee22444c7833701220d8c3a78587101e022c37285ff1212116c2dd84f712d60de41de820b0eea1f72045c4e906860cdc49d819100ee2244048874f0b0e203c4c78363088624d404586e9127212842dd896b09a20ef41c389a3093613041334ba59272265c4538939132e23b4363426792b2167212ec25d04ce1a92543c6e9150d2cd62c0879c950f110c53384e90bd2188c36686ba94f3108c20d826f02ea1642533c74f14cd1286026804b0941299e4038a7881af07ac06b495984960a6a4a9c2f905c6120a446c24b1575217e49a84bf104f05140df480b8bda21323c9c935097e299a3c0c6c915b21ae23aec18d0316254c4d045cf8226046c37b458996d6209c1fc434f88620d3a23ec7830a2e2d1a23dc17b000d116e37285768013110c004875b0b120e2423e846d127624e43c9893508f6186c22d447b9262012c39281fd0bae1fa43ec836309360a6222dc589071224ec49c8231117e190c3ad8793126a11f423d845b008a2ea437c445b88b61bb436686ba88b700242c4893904620e2449d88bf110221fc3ad8793126a221446f846d08fa118c1c785d708b600243ad8589071224ec49c879308fa11b411888bf10fe190c442847b0886013402180490df2173c1b1875b14f1173e49a875b0b9e015459a86968b9f01c44078091108623fc53d840d09421f642e787e70b61116e22d895910162314340875d09ae0d8c37786bb0dba1e04543480b8eb61e4c49a887f11be220422d8959118a1a043ae84d710161bbc44686bb10be0e4c36e878109352a1e55d8113150e264259ac11302360a7a2c4c61b0b112ade089811b0541217649880f5156d162642e8589126200243ad84430fd21f641b1834d04de108a4b4c8ab08452276089811b12c121762c4885d0d121b3435c485d801224c4547875b08f211a439285d70fd21f641b1849b0699200631185e88f7f110c52d814b0bd11d7643f88810fb22004405858b04d21d722c4c00908e1116e4ac875b0d721adc46a86cf0dde162440087be8013002422d87e90eb61b34118810107120e5c49d8939117e1e4c46f8885126a190c498835d009621645d280eb0a7a176c244445b80121b3427484430bd2108c31189690d76231c46086890dda24d442e84330d9a08c44c185c3147624e422d885690bb24c41ae804b0a3e032c4e746438d9a260c2e1896a8a3f24c40b1816106ee216459a445b913a147a132c93903b6080c2f682651099052e0b08376801313a411887530686257c49c88df02960e3c080838908f60e5c23e86f9077a273449d8bc900e2221419b887f110224c404883630b0e13cc3d584d110ba18742dd80090d661b8426b875d0b15052e1a184e9088617a4211816115a22f2449886430296110c274842304de0d0c2f48ad1179224c4321843302c224e446f8231102e23fc36388e508b60cdc4e680cb053d1d76453888e829724d40c5834309d2110c49d851f155a12fc0a28a0d0296032c3ae89cd066e0d6c1aa871688b724d40c5843108520d6c1aa8ab90a16124c22d871702e61d725ecc1eb034d257e024895e82ff05ec0bf837a97af1b2c35c4bd5972e2b2a5ddc59f17752f3e20a8bce888b111449e4bd393ba10ea5e8cc5f12412f3e3c18b4696f730f44238b7a885b134433887bc877710b41dd4bcd83160f62085c10b157d2f2e655848e979302ac4c74b958dd22e525e3ca4f18912f16656848e95ab062c1cb86f909aa2ea245ac1951169125e24b8ad4936721644c7499d992a32bc4ce479391be26ca0a7c5710f621e4a097c12f029d2f0e38686d0933b10ac655899c88a31cd446f8482881f103c2284bc18d021b2c42d499d891e24aa414c82907f114a647a899d0a512efe4ce8482977b0e843884bbb98922ee662f8b14976f32344564b3d89aa136a294c2c50a510ff66578c95085632ac24786d907f92c1e24f808303452b562498a6e896b12d459e49eb993622e44f545e59a02344469387890bca10b41dd8b5b0ef2348c67c88cc9367205c18840638082018a3c2cb6316d61e1458344f19936) (ReplayFast.packedGroup 6 0xa8c150411f92be24e4221871511521d3c08f838f07120e541cb86f91276273426a88070eea022a08fc93909d2094c08f817d035e2e7c360411f84a613a4360811f04e1094e3a7893b09d21f9440382530e761f7228ec5bb0a391d761cb87be8e4f27dc52b46e78bb20acc55c46c7926a07f40c5804b088624ec27f8247048605145a48793016e17640bc80390306143c1ac8ab88d831d3c3f2893911521c540048443100e1f742f4875d15a2114447a848111ba1824260890d0b021a9e2f3864c84a7002448c844310021d3c3f2893911521c5440387dd0bd21efc39c875d15a20e04228837904a6047c5c484db12691a1e34389a0845b1ec43f4874f126a062c22183850ae20ec411686a589ea0d8c3908ae50936092c3cf84c10bad1a6e36485f10c7119d649c85ed110a19720efc18b12720e3c28a827912d611844e488f10cba1df45ce850a832324e45d288e90321016e02d81de823724c4372811a8cb7092c37b463b8e9e23a43d78b028bf312f41b083ee8b9f20645e14309893e0c222c0c3810b0227e43df459b84be18cc26888350afd067636e819c8b3319a431b45618d9a26c4141856114be0aac2e28a1117221ef447488f904c6225a2b2c2690c750a1e3d782868ab3092c4e7453385560a6228ac93912d609e432e89a30bda1304266c4d116520df20f1c8f103c512d649a83150f89079e366825f03cd0f4e09b83a784860dea13cc93912d621544f7855884cf28bc38b828283cf1b3459141e3927222a4553405d8bb201741bd414f8d9a1ae208fc9391152179c41085148013186c00440e3927e1a24535400983c6002449f8753088624e446f82551276051430b893103fa053c1c7810114a221dc2de89ab031a047c2eb8a1b037e1c942ec808f09360bac05b802f01c60d320a7c93103fa002449c825512760514366893f0ea6110c1338443001224e412a81e7126207f4025893b028a24fc46f86cd0ea608c41ae8279120615744fa80cb0772147c0bc866d0d7206344618a1b037e0ef40e781d30bb2024444f8533000613440a7857114be166c2cc42678fd21f64139872105d22ac413780cb0d7206343448267039109e649f88df0d9a21dc435881f0a561aec29b864714bd047e08f8278870707f426643578dda06e217dc09115010bc6021829885d7040452b42d783ee299216ac5ed135909c64038270850f1eac268853f0cb509e608983d284e70d8c1ae87d884e31934518426784ce107a136c0910e4d06760ce82ea84cf023c05b4255927e1d4c1ab41e7823e044c0f3424f92922ae40f581a2846f130c0ff850083cf24ec0a283d683c7002449f8753126a1a24481886b11be24e20dcc6cd0d75064649c83bd11022e920bdcaa31359052e0ea8a2e821327341a18336819f201c42540c98e722b6205bc1630295016e0f381e306f5012633a87bc80130024171875f019e0124498804b08861b3405b8ab7046a08dc16b80c909d2267c16a805b00ae1644073826f0dda2a5c35d40c98012033c1718443009224c402580b7156e08d411b82d70472094406482e30ebe033c02489310096110c1c481090712033c16787be82130b5402d805714f2039a064c24d15c902de02489310fd2128a05ac389096901d649a81fd10bd002603a84e909ba267c27180491262012c00484430d9a1fa424e84a30b9e1c8414b82a704de032c54b86b90d76063437689c5126a0afc3c9824d049e095411b80b7046a0be417882fb0a1212dc51780b51262012c0228ba904ce064205ac0c901d620241c180550372126c05a817b02c605e2064c1090192213c0d1426792de048c1bb419192620a1c5da849a81b722844a540899a5e1e2203ac443009224c4025827902020e241cb826d113a15940248aab074223f41d9800b08862c6423e8b71122234bc498889d187a099c54a804b04f204041c4839704da32dc3a78c8d0d9a24e449d868d1a160e3c67c80091ab6242434d82ab055209bc0f2821102c6188c37c8ba3032209c45bb85d9011e155c2fc8273185224241d088fd076611f45b88845191a211c00583630daa0e1c24d895d011201d451a80db16da02941d382f118ed17e6572824b149a17e45c8469b8e4212722b2c5650e4212722b2c93503fa062c22182a904de176410881630df2023c0b981c88aaf14f4244821914bd09c65c286a9187a211c1398c291236247c5d18b6904e10bd64cc85d10ae20ec2133c04915560e842218279071224ec4988101072e011437c804b04da06445d48935163211f45bb88fd07662dc45c286a9001624445d18b69089a24240538cb7191a211c1c780091ab630f444e891f04e21c84133855684e330f4697874f108a1b34423893b19f224e4118844304e60aa41378c2903ca08442cf8c4918be2484491898b125627746578c99162e2dec61883f9172e2e045b58b6311e217c418385750cf61a6c4b983bd0d8e1ebc3d582710dce21fc453894a84db0d744d98ab705ea09b411a8565054109e6221804912621fa43a78279084609bc39087d88cb7196c31a42798096110c1ae85e90846058413782790542032c4d945c98d4a1a9c4e289348a4f172468e42678496032c2ce8377012201c60c88070809311c429382e30ebe033c49c82670d9a170c118844309d20b3c5688a6d101613a449c84430a4e2b4453682cf05c6))) (q (q (ReplayFast.packedGroup 6 0x11e4234861712621b3441f803506ee13a43ad87e90fb220143ff846908f21b34598885b0c3624d446386bb10861b7c41c86c7087a0ba2363c93b025a173449c46c1956a1cba160c689126a11dc234847917520ddc01a807f039e208a15fc6dd03450af60e681cf057e0af4160837a8d532ad4281c37b0936090c4b04125913a140c092811712c10ab61568ab88d0f0f3c411467991c219e2315c62b03ae07744a446798eca29f2321c99b116d17362c588a7069d16366858d011a2219e4693858c8b871f643bb87a6860324dc3e483008b772dac3458b870d5116de0a38601037d16ce2ba87e90b4d017e498837710b2011c02f45b186f617642e645a9871a0e2c4e6459b933628222c0cd250f12288a2b6c93f0eb616f22b2c33f1791158633f85b68aaf1f7427b8b0c887310e4108453d8ae226042d3451d9262023c5c545019906140228acac106ed11be499854d0c361454134846e8a2b24cc30d854d0ac9108615b84208a032c5449289ea89e7145c49944c9812216cc073447b926a0ddc3948143038d115e49f868914e911563448888884b24fc47f8a90878f2d8c49a8b790c22109a1c0cb63126a2de43088b56869f1f9c4654329831624d40c688868573006400d801d0f850ac60c689a084e330a420a88fd16662d1c38886130f0a0fe42768c3104e109b649884c1097e24d42c2851c84cb14fc52f41e383c624e212fc64d158d08b62b687f684330ae4158416f82de13520f4c299022a0a5a0f3c88510e9077e36686b88357092c14b416f8152115208fc21704f1040e403851c801324e4004893f0d9a185c498804b0fd21d6c1398a8f069a2b9415482a3127e237c12a80e3127624d40a282470bb2040c40f885b031a14ac0e4837f011e02341bb80b7071e0f4a081c93f0b7a21dc0c68a1a813b24e43898ae6807316fc49140098012137427184e9088600e43a787e90fb21c8415582a5054e11c4498804b0946267c49c816f126a027436381fd093608b41c38b910d9a24e429e84890432186c52f40ff914e1fe204ec935126207f40c58725011a12dc07480ff129100260b78935031600e4366893908861fa400489310096128c0fe834d15ca0aa415582a3049617643c9893b045a02741c78395020629b431180b70aae023c4b585a90392130408f4103871e24d449881fd0096062c2ec8793127608b43a787e9127219d45c8853d091227842d185db02060ebc074837b0122175c1c084570356243204ec16f126a002449881fd031600e43f484a3069a0a8c15485d90f2624ec0258ae504960aac3a786cd1272110c40089690aae02741c3867504be126c29b810301e225da0d5c3ab034103c62b683b080131d3c01c87e902de24d436689390012110c2e18471100e260c0ef864301e20e3c1ca8397035610cc45488a7114229b43118ad1016e1aec37086ef0b6215843de81e9064e161c1d7826c83bf00e43f4874f08e21b342e1816f126a062c49c8009088624ec1c4861b1232051425f892d12d20f6443d86ff04ca1ae435d81e70e1a1bb429b852b09921efa078c47102de24d40c586cd12720024221880112d203c451d88f50612296c26a84510a62166c26085370b0225da0d5c67509a224d40c58939132213d4260857b06fa14543898ad10652135204ec935031617643c9893b09a22e441c2837b0bae13f4260809c81e319d4268899109ea130447f857b01e105be37186cd0c361aea08fc14710e903c6452873504f101ce21482a7102100e6352807303be00e4498893506c6012c0fe81ab069a023423d403980e624c40ef893503fa1d3c022804b001200e44cf8395072e1be456a834f014e023c42587d901e206ac27f88e701f203ec1b08266807300e4274849c807301cc49881df126a07f40c5804b088600e404881ab09fe0d641b0868703d603e40e5800705ae05bc2f4403983be01cc49a80390e9e16ec3d9849d126207f40c5804b08860d740558559023e0f1c2ce84f3084a03e4260898d0a0209aa352c4dd069d11ee49a81fd031611ea27fc935031612dc27f46878e2e108a23dc2a705520a8c24d85d90bae12dc25e8a2f14de11ea2ddc931126a07f4025838109ea03d4046836301d113fe0e881c4870324d40c584430d490c2600980170eb9077e0ef89c50d9a186c35d41df8dc6268208fc34315a22f2201cc07312621d3c022804b1272110c49d83890072186c08f89c50d9a1aea01cc935031613fc0fe84bf028a2d241258243048e077c08a893503161e4c12385d9016e00e20efc85f0f2602dc1bb896f0e4202442ec81d302f20eac30d87a5000619b43d884d10e46186432886cd0d75016e15182a900b5047e37186b682372d845424109861231da039c07308e1022e372868680e724e422184e90686257c360838f07120e541cb86f9127613544e6838117921d3c40380730c46187c536870d0236022a039c6c1071224ec1ca83970e9e257c26a86f9139a01c404885870f5613a4084835b06aa203c4038343179201dc5b0838f0012047c529834f127201cc37286cd0d7501ce49a80730eea10cc21481df157216ec37086ef0ebe17c4524850b03d6124c133477589d20d0c5e4881109360e1c26886e90b751d7e2198975042e1b3c2c546c1888613a440086cd0a2509c65bd8b7d190222b464a8cab091e1b644c342538486) (ReplayFast.packedGroup 6 0x5c01a82c101a9013e0cb868f0d221d94274831d08f211a422f81970d021a24499861b126a016c032899f08ee029c5d4814d018a010400d88c7009e0aa401989370196102c408808504f9032e0f389610946032c4738a5281032e8c0cb868916f21a0449980810a2e2c641da8b2b16662d1c49a835107f230f41d98b710d162da45278c49144e002c488844d123a24843478691118e186c3b2846908f213a465b8a950d9a20ec20a883f18521c440278c310c2624dc63b8b7b07021fa458a8c8116fa09cc6978c9b117232344948cb10f6a211445689dd10c6224c24a8a771a02345c4a380d10b1903563a0896681a32ad43d2405b88f2065c34084770d1224d45d488c71266186c22f8469133e016c20c840b00ca034423c846908be24cc30d81970d021a2449a80650eca11dc2748349007603540a8872313720312068c04f0f2224dc1bb814d018a010415480331022021413e405b88f2065c34084770d1224d45d4868f0d2224cc30d845f08d213a44cf8065024a065c34489350082016c1a487231371016e49986171746065c3448b790d0224cc040851716320ed45958b33168e24d41a883f9187a0ecc5b8868b16d2293c6248a27118e013c63b8b1500162444226891d124230a46188b7b1902326c494893708f2231430d876508d213a465b8aab07421c44309838116fa22e465887b513ba218c24a8a7701a21b7441f86bb0dda323442288ad1126340468b894703e203dc4dc82a906c6256402d41f18d5234bc2c640d1832e231c027893708f21a0423b8689126a2ea43b2845f08d213a44cf821f126a1e44018841303e207cc00c801b13721bcc1b180d0843f0ddc0a681f313720d8c24e4125818a04941d6821e810b032c4738084843f22740f8889508261e441bb41f3926a031400f805c83e322741518810832f24cc30d81de829b088444a4149884e224c1d480d3908a31e2062c9350bb20dec33b809b104502064998081001224da040c933009e231c366885a80f70ebc041850680b7065c2ee404f809e0eac3b2893308ee117c234847909d2267c49c85e70be217b436682bd1262092415e893108f224cc02789390d9a17b43b2846909ba138c4cf805b018a0ebc041808100f6141c01a885b118a1a2449a81d1039a072c0698689126a072c0e8827306b2239c55c871704ce1c6c21b841f0446245a069c7a503ce102c21b827f1572186c52e8af115da0d1c1be85ab0506175417740c592661b3442d82bd126224e43b2846908f223143448935039e073406287e906e209cc3d2893a818b1a2449a84dd1266013c22f83ab127217c45ba8479018a052422f804f075624cc49c85f108f203145ba84e309ba016c15e89310d9a179c3b2847709d2267c1a580d3166224d45d481d1039e073401a885b118a1a4410f831d06021c6c13e812b0816079a0a4c1f103e60534271805b057a24c423b8c7906020c2c499804f12721a2449a81cf006a073446284e309ba016c27482bd126211e436685ed0bce1d9423b84691746267c0018041068a186c32786bb0b6a06fc0a4843d05d2156c31e8a548617176408b830b15fa2582124c1a1010201ec01a885b1266092413987e918f2186c1e24249918a1a24411814706de111421e88d9049224ea1b7c93306de092c30d8a5d10720f140488c7909a21e821e2cba30d7616d441c436f852e011c4ab837685df0bbc5314345839a2aec2c8824b022e0d8c3d3875f0bb1013e0278931057b163c4994241926a07f450d421f91be239446a8677039a0af4120834b0832102c3c883770446000410f8a290a5509064b081e704960d8c2e141e792c20a64020804706f609041bb404f8eca24cc23484790d9a1dd446286891272013c3f482730c3620fc1b8893b156a1e92027c9330d9a175c3b284e912661dd449c86cd08ee11a423c84dd09c6267c35a883f006a2e8c499865318f21b3435a883f0b6a20e4348883b0d121bb463c85b5037e051c3408935057a07340e584ff0d6a231464681e711ce0d1421e89610d52090c1e2872f06b22ae438d8717009e10821a2c7f10fc6239c462893312760dbc125824912c225542228443068a08c42a888810dd6265a1b7c93b10ea2364440887f06de1b7c4a545d78c361aea1b8c4e90eca1fa43ec847908d224cc36682730c361ffc35d86df06e220fc2e685d708f213a423489330d9a186c41f82930eca1fa4139800105a61b1c0968047156a2cfa2ebcb9f0a6e297c31f8645068a21e455a87848b6b1ad43488689126a1a044628091011e32340f385d707222ad421e837709362584023824b0b6a0a622ebc93b04921e741b886df137a04b2124c71f0a560dfc1bb8223049116d61b1879c83cf20ec4238c29126a184458c83b507662d8c5b78b79170a2e6c5b4859f187a312462f8b150016244c296891f0b7e326449486ed12661b3465b87d904e616d45558d2f074211f41a883f918622dec6408c951962277424a85d71656145c52e87110c260e045be88ad195a218c53b81e7070e006c3a2886107ea342c449877683cf1e9449d8d0b0d1a250468a858d1126328c43087950bee079a3d2c43d0f0b1cbc00e86a88eef250c68a858c8baf175c24d834c8eeb24cc366885a8ebf000c31e475d84760e92392c65303be1a4441d472389d21d9406746e1900e13da363c9330c36)) (q (ReplayFast.packedGroup 6 0x2ac49886cd0a2507de0ef86cd031a168c10489b10a5610cc49c80bb0492122c47a84af06f9065e30d86cd116505d622a893e824b24e4522896b11fe17b41de8a1306f901561c38860805717b41db4015802a24fc01580bb127900ae00a81ff031a0ccc19a848300561cec39c860704ae23d41fd8936805730a419a8333005607fc00a8b2b0a2e0f9c005861b174634bc36688b30a2624d45bc8aab074223f45998b4716e21a2c4888b691236167c61e88471892247c62f892100a902ee30d8397072a216449886cd0a250156614818d0d3223d41a88c7707f22c546188b7b00a900560ba80bb002a35640158a9303fe1a2449a8611043a1a3c61e864d185224f45bc8b63031a186c28b8b2b17460cd419780ab152a1b3430b84150d762aac47e86ed0dbe1bac5998b4706a20fe46188b7b021e0494094812f1a160874347864d108e30f46148689126a1844595851707ce2d8c5b78b79170a2e6c5b4859f1892317c20a88fd16662d1c1a883f918622dec58b86cd00162444296891f124234bc49e861b0fa2323464c892902d2108c2228939191a342c6ac88170d1a1d5c43b8b1118f2236c6408cf9063e32543b98cb108562c64139894110c209c20bac617126105c630d85f70e8e238c105852a82d335642198065163e24e467c83810d1a1d5c1248b7d18f22184280412f927a24d439f843d05720d7c1e6842908620a5c14f80e1057612c2094c84707ce2dbc5c28b9b16d2167c6248c5f162e002c488852d123e2484697893d12761cfc1af84b9127233e42198429086232341248b1904e6042c64c83c1084e21844948c8307f90496193832f066600ac30d81ff031a1a2410e868f127a1b3408786bb0dda02c405d8015126a1f3c3e687d1066a20fc068893b0252006c01181cd0d2e208c04880e1028e1e742828557024a111409741298c361b3441f80d112761aec3768935093604a424d83af000a05a402680e1037e16dc09784451536025c0f34169853a1a0c358893882530dec020829d04961e743508128825f197c3a386690bde0e92094c49b00820e4c4a8410f926a27d441f80d111fe24ea05dc01503fe0874347893d0d1224d43268a930c360ebc19987d1065e0c9c1c7810f016202cc36686bb017624e41c7818d0e6a22ec46f8a9d05fe04740808377012a06843a081cd0bb2126c02082990726102431f86f315da297a05dc87711fe02ec49d410f8c2e24c205dc2eb0e4d005649e8015072e0e5442c8617126100560ff88c5118e230449e8689126a063430d87cf06661f4419a832f064e043c50683a911de182c21e8493126e24e42198429017607fc49e810f12721a2449a83a9126e10f425f88c5118e23040c687cf06661f343e8832f064e2b6c09788bf083208c452a8015053e0aa415185d902522b5c57d40bb82d202ec11f877b04e6035205dc8c511821a2449a861b0f9e1f343e880bb15f22954295884107fe0a7c10482a90c6e19a45844169887a12fc20c8a5507a20ffc14b829f158611cc0938405080e05a2087c9390f9e07fc462893b15b6231c34489351526063430d83af0f9a1f4419a832f064e043c09788bf025a1c34125852b041205c409488790d6618fc52f410f918e23041d782bd04620ef4139810e82e324f422284a7053e197415482a3075617640d386dd0d76191452f412f83fe22040b88373025e04a20b8c87f0c3609a435d86df0b9904be35986e9126202ac17a41298c361b3435d410f910a154c115896a80b327d453489d7111100ae015818d021e0cd40ef8801088624f2015c10f127a00ac19a84431002077a02acd5b11ea136c49b8c77191a33e44228c81193224944ce402b927a0cd4199810f043a0ebc3e787d1065e0c9c20d893711ea1a3c344864d126a256c21484310886296c49c85e9100205840b882bd05fe0c142528059102e24ec2348145046e0ddc094805505ae0d5c0978339044200ac2c8417182c2088c114826f06ee164402a804302e205d41104059888624d449b8735094a21dc4fa81f711fe01642ae893b048e02da087c38f066a0cbc30d81ff031a24f436685130d7622cc49886ed0cae194449a80b101661be449f82ef069a012c125810f022a0aa428f85d9032e286c43841ff8c36077a0fbc9350dda25e40fb81ff145e164423b804309421a0c0488a8288ef0a744b1829e88d3088c3fd445f8db6223a210c61f0f01095e12b8a88883700244994419875e0ef4118877b0579016649a88ff13ea24ec0a28058881b24fc5b088f4881724dc04182ff060629c408e805c80bf0d7402f43ff92760f6c4bd83d6878b2ae4252850a868f07ec1a343a9806a12fc5e6437199460c641ff436f8bda29121a3c9310e560df42bd840c868b24c42a5873086171bec1bb430184460bfa177c443139d04a6094868307ad0b0611189f6857b24dc24f82c505fd0a0e35d89c30d6d07ce0f9893e84e724cc366861b14b90926499861b0a9d08865708934843f24fc3b281f381c6275c52841f1920a24fa0cbc93d0ffa0e2c1bb415191be15b20a6c93d02c20e5c20d407980f222d2092c24b052d03562f0851910ad032e4558938810b24f4219841c81030d8c1ae87650fa5019659589331632145c5b2405b8f46196c3d0404f8e161b4201ac933006a185c498403588be11e40cb86810d1224d4040804f001e) (ReplayFast.packedGroup 6 0x16461a5809481e703dc02080f2855f0abc15642ef86ba146208ac2ef06ba012c08a85908b8714ac32145c19656145c2c045b78b762da22dac75d0c6916be065873e8b5b1d3c3b48937093e121a284c4e90fb1121e243899f0a110196032878686e71fa41b9446d871e0c7c236823e80ab01540ff45ab926614dc52f45a9923a30f462444b58bf612d22d2c04b08860a5a2c9c4150e2106ee18f81ba8b1b25740838b730ee516065998b4681e31fa407845778ea626aa2b6c08303462c1c5624425902e10922b2c72b0b491576552893886a319b4499413182620d422abc9370e9e18222a9cb851735151e49886f10aed021e04389388a870d2c49b88e70eb61f6217fc735160a0bfa29ec75b12e1021e1d5808713ae214a294c31f0f3914962688b4106f914661238ab08377051c0dd87c489831304499410392621b942c281028a2b24f421e85e884b724d4372858504b514463b38b348a0b24fc25f82448a032cf449f44ff888213fa080c101126510161bc864d08090c3e650830f194513fe25e83ee88fb0a8c23e4095926e020c24f809489f330f41d1891e89b7328418c886105b60e1c5c944c98fae274c3ea4493871e24fc2128765092513160e684fc80cf0a8c154806689831504319404989f20122257c6e90a9a19821f8cc8d108a32546578cab07d72774431849516250fa61f483eb07e229ba253c9f30bd112964a385e4894317c41cd449392ca24ea244cd151286160223ec229050111ee4df863088f3063445b861b126511de37187ea88e70084011849b048610f44b0422f8d5608bc3514469927e205c51e417b819605ea22dc9330a82283a22ac83f01a10ec60be864d0761109e33485470cbd106e2a48669099502ee3a68671017510660c586768813161448486e0880f218400181fe880b148402743fd872e13520e1c0910b0a070a1fdca2b06f50f9e004893286df0dbc1be41c1838206fa1f2c86307a32edc65643c189d20d4a0cfc083033e2a3424f8876876318844c943a9927e2efc243439b9266187c31943818dc618321b9c48904762a7a1b8c93d06d70024499436795a218121a9c2c50ac90d4636e86ba867307f4025817880b312fc02c432f8a2224fa032c41500c90c9e51a8932863f1314485893a8613150436685ac860b0ecc58c83b482cf24cc3118166823f047c4994287850e24ca02cc059127d017e02f893086030e241d440b9927624d409e882301720ee217dc0b70a290bae3df893c809f206402742d7861224f205ac0b5127d0af622d8930857714a449f42719162241a137c525127d095e5818936848b24fc2c98480847f234c49f4079859601e211bc6ed0991087631d893683570d8c0d540ff8db603fa104c189175107fe1b88ca083ef11f4499419794e624fa0b8c9350e5208820b4c6ed0dca06fa09ac78f126d04be4b5837d0e3a04b2094cab5057224d45d687c2824b063439a88c10905043e2478cab195a211463c88ac82031b3412440db874a132a05dc8af0735005600a81fe812b0c0449b406b902e29ca00ac095017624fc34786910c9a30a43408b63031a186c0cb8b79126a2e8c49e80150f9e1f343e8832f0d9a1aec30b89311556043c05583a1076204942d188fd02e2150c10483b306a22dac2958b6f07f22e1c1f2828d05a60b646188b6910ee2dec2cf8a990a2e036c4238c3d18522d8c4878b79126a1844489852d123e24841d080b1127a0cd400087bf10b21bac39a8b2b01562a543768d59127e34bc199832f064e24dc49c88db00d608a408081cf039a1f0c379893b1a1605a2080c0b1127a1efc59580ab152a02cc49a8611187a2de408080b101661744096812f08f5040649d812908f501ae37689350c2230a45bc828100d60aa4151849b0bb204d4510822105f604a204ac38f017624fc340818d0c36065c49e80150f9e1f343e8832f127207dc49c8935127a16a449d8255127a16a449d80ab12620e3c49f8333064e24dc04188ff10ee1cd417f8101139a02540ce851283ef0ec436686bb0b460824295800105a607dc3668617021d07de43b88db03ee16bc3ce41f7926221641c686eb025a174449d410f821e24c206dc3b104ea24e449f88df0a7a03fc43b8aef06da03541a9836701b505c658c847c8177186c36680bb002a1f3410a80ab0a2624c2092c6cd042902ee3e68015127a02ec0cb89350f9e1f4449c817103b60ccc19a812509a21bd40fb80ab126228042608bcc83ef0ec40ef8a41031a1304462848082e30e541cb8859139a24c42e083b0824b24dc19a818b11ea2f341d484c1127605c449b849f06660c9c055808312620c0c2bd812482e30ec41228a3e824b1f042c340bb832e24d449e80150f9e0ccc3e687d1066a07dc05d8309001224dc0b8893d03ee04941c78389127224ec4b581df11820ef2092c93d0176002449b8335032e24d41d4893b03be24f44ad84330f9e1f4446388c1024905c60b88333066a24e41c783950712273442c893b076224c44b581df0d9a171c2e283bd031a1aec39a85af0dde121c2c384c106d614141be877d0bda229c4cb4171893e122a05dc1f7032e24d449e801506661f343e8833503fe02ec10e88c5118e230436983a912762bc41be8171094e1df210ec18d09161cd447a86d283ef065c49a893d002a0ccc3e687d1066a0c9c118828d03ee))))) (q (q (q (ReplayFast.packedGroup 6 0x82c31a865903ae1bb41e781be832724dc1c88377032617143278932832b205c10d806f12ee02640b482ad127e065425f893d09c6137421e809110de2194115893d127e004c1bf82c8845724dc3a7849d044a28cc106820b0cb21bb434f84cf079e075a034c0690389089e32686aa844b0dac49e421b926a01bc4bb86270efe24ca037c2ad044a086c0ef893280d30f3c4b083cb054e0a94034806f0c55086e4e082ad044a2684499416990da21a449881690a2225da0b4c86510de24c440b8819055a24f449f837f02fa0244499861f172a002449b83910b0a24d425f8193028a05a436686ba833724cc45484a0813324f421e8b19076a24cc1568099044e086c0be893d102e24fc27480911a5e356c436886910320e3c211822b058a0d9c49b8c77191a144459585c1108a2e8c2c189311556145c5de87bf08961bf45bc8b5f16d212fc1af8341125a18445c0898919f2113c61485a9186210a42df874d0932248c15a8bb9193232bc215819b16c62d7430a87b70c76320464a8cab091e014448086d916fa22b2115c2ad013224f440b893f09d20e3c2c18935097e14c20cdc19b14b2274204cc93d087a24f440b893f09d20e3c04c89770aa224c41bf822b127a02640048932845724dc177840c813325dc2a88931013224f440b893f09d20e3c253886f10ca0d742af86e30cb214c4026822a8abf24d425f8530840f081c499422b879a0a5a04cc933127a205c49f84e9071e25a425385e906fe21b4437886910ca1da416283670656135449b84270132167449b838f127a205c49f84e9094e0ab443788650f321f2c37a822b0d360ab43cc87cb0dea08ac49b893d102e24fc274838f094e02444378865097e0d7c49684850aae1c4c1be855f0f1d1a6e49a86e307c619645c8804d05560a622cec23314f6081e4a782070e8d157e371855e8aa325dc49e8817127e13a44378865071e10f42f484a70aa22b445ca4551927a205c49f84e9055a0e3c2c28935097e14c2216c6cd0ec10ab64998819055a24d443788690dc624d435183150c421b3435d42ad855a1b8c40c82ad1266268418a86210efd0b2625587a2856f1a6c49942ad902e24fc0c582c910da21a42ce8933059224f4004861b10da21bc4348865055a24cc164893d0012186c43788650aa221b443482b70dda0f8c35d86610d9e1e7c402842c856f0d8c49e8817127e12fc068801908e62eb406842ad92622e54288897683bb077415b85d883bb0ab437341d786c621bc43286f7052e013432c86ed096206fc1e581d703ba28ba3c7c4bf0f1e258414c83cf009a2cdc0df478f897e0a9c15284988593205c49f818b0f5e1da4434886d102e24fc49b879d100e24c425f878f05920b2c1b187b505d2208a3dfc7270d151ed60a183cf0e5b1cb41bb47b383f2075c04681c48f5f205c49e89370f4624fa3d2ca2f12c11e8e25f818b0c85116e36b845a8f43164c5ae47958c3e1dfa250c53b09411e3e21e893c8f0f178430c478596ee2d723c1c6890d6d1dee49a8b790c222e045ea43a187422d1c4f6897f17791dde3708b3313da170458d8bbc8eeb24cc58c8517179d16de48785b68dfb1c8c39389110d161bf23afcc6116291d766308b168eaf3184490475198be2c5a2d4ca4f0b511d365278c4a8b3f167c2d447418b3e312a398cb9915950fe65cc83f8860b0c145b7472b860a2dc2005c30500150ece1d98b6e8e4f0ecc5b847238766002a193c3270f0d1c461938b6c882b10543c146f1882a23f21d0c3a10f051b1e2198445084505ee0bd89388b5b16b449f4367932a0d9a035c06b127d1096212893e82a3054449f44c5898a24d217fc8df05fd150e1a18542876306041d846a181621a82243c487127d14464038510805f02cc01745cf8ea2173a312c521019d097e39c8763009d07de5d186cb0da230a40fb862515560e8447e83b304be19ec42d462597462d4412f83b3076a1c4458d425f8d8e1bc20fbc1f70d96165c42d86250c4e19fc403852104bd07de55583a1163207da388c61b0b2d128649986c909411c0659984f3168d16de48885b68de32b243788b688dfb2da456445b78b6e2b22378cb710d151bbe49a8b790c22244a370c3a111f91b465d1852d0dc2002c368891116de2d8c3c689328dc30ecc1da88fd16360e8430b8aaa8db724d45bc86110aa51b465bc89350016184448946c780162dc448846b584120dda23dc47b12651ac600489328d5f189441246ab8fde1322350c2c70df911fe23f89328a3b24c41ae851c841f297c10784ca8bfb186c49943658bfa0d9234cc09506ed1476498804b0a391a5e4ae810710621dca341c8b90f6919c624f89370e1a24e201ec93106f6131c01e80ea8bab175449f43d198f222e41e8423b8a8208ea32dc76f127d190e24f8487006a0e24246463b963a30f440e4637810629c2223c34317910fbe1b0844707dd16462c889368c6b06340c58b61126a00042cd4633927a05944ef46319276091c556447b88f618da311c2c7059e287c49b45078ade141a309c0830e0d181649c88a90ce917be03c86f8873724cc0cc817d115214ec1cd45e5863e23fc12243cb879e0f2c09e849b12c1178635781d312691776697893d127e062c6ad84e51255175e39e88148bab0e2428245cd987a211c48f45c7944a3202244c0510911171649a84bf0e01) (q (ReplayFast.packedGroup 6 0x24da0cdc17d0335077615781dc8b5b1d942d645ef8f6624d20b4c1691275064e3ff8192892716fc4924165927a17bc49d843f0c6224fc340849302ca107c4998433134e186c33c466f8196107a318c631126a1e344994631926617bc49d83890cde10fc0a280090c62186c49b8079016e0ce433682b70196123a33cc647056d19be49889330d922a2a2f7c9330cf219bc2f7867b0d92221a2f7c9330c36171449f84431266002449b89350bde107c06585f10d9218e432382828cdf19bc3c689328cdf19e40228933001224dc2e2893f02c224d403c866e8cf324c449986c9151519be49b834b09561a6232fc43310a518d6310832c8bb7002c377414b8296126a15ac2b50eb9149e55f85db15791036293840d12950a262ba87e9085a0a22313caed04fd17864238b3a8af32e3c2f08b8c8747008c01083a28acf006400d83a282cb24f449f868102c9052664681488ac315e42b385608c3f18ec640460d8d0224fa0d5cb79035624d22f7c0450bdd171634086788b3b160c3568bd48b1325ac4ec458396be1dea280c93f071213a4280436d86da2c8228ec93110b214741bb457d98f22ee22afcb670eb9156e19e89b28aa32f1c0e9431799420c5c65142ef98620bba0d5cb5f035514a65af8b3885df1d341774511908e2eea267c93d07121fca247c43f154112265ad8d2f0ef1115649a8019175d03a60d681a901d1112649a81fd104d01be40b806e84572cac188839f04550fc63a988d487d724d45bc861116fd06fe0df8cfe87a32ef4169c6e9155508de34585bb0f1a2d8a0e9c847177107063088588809f145c5af85171746013c3c6882916f206ae5c0805f8c22113a027cb6303a500a62248862801b24cc31481df0c5224cc569800f001a24fc0b18629099e144c4988011038224ec0138029031a0dfc29586811272013c239843d12662cc449a8ba316562c645558bbd0a2e0ed42e08b5f16c6074c3088b7916ba185451287270d162da4619874d0a221d7437e85a906d62df46418c9b1252207c3b8868f0d22356411b81ab0dda0704686893b0c52058c49f84cf0a2624c44998b31126a0dfc2958ba30d022cac58c8aab177a145c1da85c116be2d8c0e9861116f22d7430a8939144a1c9c3458b6918661d34288875d0dfa16a41b5804f16fa320c64d89291ab20044007800d0e1a31e4169805f05720fd467c848e85a718a40b1893f099e144c4998b31126a0dfc2958ba30d022cac58c8aab177a145c1da85c116be2d8c0e9861116f22d7430a8939144a013c5be8c830e1a0f446ac87270d162da4619874d0a221d7464d86fd0b520dac4948c8d192a32c465b8d2f07d506ae381824b03561cb41ae87d2846f323464a8cb112760b4c69783f10dda0d743e78129046e14a21f8ccb707d60fc41e841c18c52058c49f84cf0a2624cc598893506fe14ac5d1868116562c645558bbd0a2e0ed42e08b5f16c6074c3088b7916ba185449c8a250e4e1a2c5b48c330e9a14443ae86fd0b520dac013818d009e2df46418c9b12523564008800f001a1a346978489127e2cc449a8513126210f423988ff03820d8c2a8845483832a04048855b166224d41e683cf03821bb4569455b8ab60aa42ec84b10dda2b4a244cd0b04aa31e467c84888aa30f34396404f8ee2144c008800f001a1ce418d804f049624c421e80810e59013e027893a8a2330f46224265926622a42a783a504ca0df2247cd2f091322e42248cb1091e10ac24444cf8d9a24ca266c41b09990e0e04189e8837b0e0c49a403d926202a401e41b798621d02073c1b7037a039a23dc933074a0df429f847a894b24e440c8850894330cc3db449994ee345425244498d060f42213c0091265094e224804b06ba094a20ac935165e0882206cd1d1136347a1e5c93f0ed629421b5c2b50ead0d9e10585c116350c8628b8bbd16b90c46595877685df1d7c15acc3d18890ab6498835d137108ae5af8a190e21086e2f88938842724cc45484c0829f1a440a7420d8dda1aea105c415168e27b44bf8592840f19bc0df41d7896e12f451741d39672113c1fc81c58c221e120dfc863080e32aa0cacb190741064e3f087dc82d30e2c1238a1682ab24ec21e83fe81e315ec5d840d18742185c555406f91be1d4c188406980de0e3c0348935127a24cc21e84a70d9a22ca034c06f127a205c49f806903161752034c817127e062c037893d087a0e3c21184a7126e205c1568169126624fc25f809110de21944528155032a03444bb8583032619a432f866104261bb407883ef00d206fa0c9c2ad01a225dc2bc8583071e01bc40b8933126e24f421e8195127e12fc452873512d2129c048886f10ca27540c9855d0e260df41d283e30c321bb40e981c481a30e3c0378817055a05a44998937127a10f40ca874f127e12fc4b484a710da21bc4348865084e081c26881d70f4e0e142be836301a1075e432838f102e01bc499893d087a25a42538937032a081c4378427127e12fc452873503262e441be83210ab9064e40b82ad126624dc49e843d032a1d3c49f809110de21a443285ed172229ec155836305d20a6452c8192832b1ac449e4193809a148a04cc6cd0c1901be0b48099055a024440b893f00de25dc10d819503261a7c34e88d0832724f41bf84e309ba064c49e84bf06fe10f443788650e9e12741128a33041a) (ReplayFast.packedGroup 6 0x16fc5bc8b81108e30f449f8d2f0eca32dc3478691107630a456f8bb90216211c61e8681127200bc10f8a950de22d8c1d986db0eea2dac3bd8c2915be2ee43d9844d0b9a16fc58c893316f232dc5d186170af22aac5a283270a4e01b2085c7b718f234bc49a86110fea2d1464087bd08a60f945be8ba30c29038e017893d1a5e1a0449c821f126a24ec24e8473087a0ba407189330d9a216c49f802f108e1a0454a86f116c60ecc49c821f0db61ecc3ba89330a2e08945958b190b26160c22685cd187a24d43088b6b0f5e2f1c5e882930d9a08b45a287510c3603fc5bc8739103e12746978cb71a1a14ac2d58667146e33e434f8c8316fa2e8c30a40e3927e1d944238471155630f424e87e9108a24e446f821f126a184454a86f116c60ecc36d8b79196e1ecc2de887713561bbc0c687b518520904646895d123608ac0328ba3123e2e043bd87f50932185456f875116fa2f44492875f190606fa017c02f1262185c499402f805e24fc49c893711be1d4c07189330c3621ec366893d127611cc1ae810b0d7224fc40f89330c361b3429585ab0a6e19941b9410b9266186c3668935127e24dc46f85bd1356063441f86c0805f00bc49e406d8f6e32043de84531132323464a4043991a100a017c681127209cc09b8b4300aa1f4454a86f116c60ecc36d802f06ce2dac3bd8b79170224d430887390fea2cac58c85931266145c49f804312622e8c1f58c330e9a1ecc22685a906d6186c0a7893b06be2aac366843d108e34343b2885b15a6194c0c686ed1a5e094c270833500da32344918c3d08e604a451287c30bb20c7c25c82b5070e12c44f88091028230a45be8c83192a2f2c24a860f0db222b41e38c7902161344153805a84a724fc49d868112721f4449980431262186c0a786530d9a216c0c68ad30dda34bc13981371686015454a86f116c60ecc36d802f06ce2dac3bd8b79170224d430887390fea2cac58c85930a2e2e8c1f58c330e9a1ecc22685a906d6343467c8c8d08e604a4512831f056a1c446408c8318f22df446f88a90a8208b43b58545136905063b289330c361b3445485410fde19342da85450e3226d209bc04312620ae449d40438c2e24ca017c9390fa224cc49a893b028a10f435e86cd0c360d5c017861712620d7402582530d42147c0bc866d14be2bb456082fb0e52298409b402f926a186c1ab86cd028a10f435e80430c2e24c41ae86a10a3e00bc0bc87290a3a298433681410cde2cb23e8c939127e1d940f94681927e1a04365885a80db24c449a808d12da01b4258476b927e1dac40f823e8c4f24dc2ba83e1163e134a22dc9330dae17c43a4845b00aa2184154854f164a032c31345478a96151a3afc797191a1d7a3e4c35914c51af611186bc8f8314dc4f0456b8dae15043f7856a8eb732342f045fb952a24c45548a4b064d178e2fd85e28e4724fc3e0888888a7277424a8cf908a5115e22b893e8e23248c38846ef927e1d6c01d815088a733fc37787230eee1a3433d8d0d08a51f1649f88ff102e237c3a9823e8f17195c22186510ab221c238cc7190f1504de09b84148f83275c43546bd858627da307cb830e4506fe4ee8c95092a06fa191c57515fd034e44c80d307c90bde19182f70c1d124624884b7090d168e37186bc88b7116c499456b8ad6168a1f2c8b907c91ef65d086ac8f6f323435145e18bc22f121dfcc81192a1ab45e58495115a1b641df479580122c6a3b8c931100e2792353c445162108b649988a90a8208b4353851a8acb24cc2b285ed0a351db6348876d11110a6e123829a8117022c3ca457996c62aac1d08b6b170224c454a8579089e0fe400281e5020e0c9a2bcc3a116d62a545c0844f07f215e43b8479d92b21e723dac4a30d811ece1d986988f5f145c59c87f516ba1e9e4d28b788f43211c59d4499986212623ccc71f0a55126661e8c45093115c62b8842c8e732cac3cc4499908e2d9a1dfc3bf09311cc6579837c838b2f540e28730837f0954686884511322e0c67c8945037e1ce23cfc61b15a51e664998b190a2e1e823c7c5ab06f11e2630d877e88af205c22b47799a021bba293c1070a4e0152391c6f70e451dde02889450d1a34323b8c773064d0d9e37883668ec31cac34544539a220eec6938452850b0aa41424711992a13c45e5842b0e211ce633d8738887324f4214843883b307640a5428798520bbc14347018e021efa204c763081105760ae83550675101e20389f08ebf328c4f8474186860cda2f0c5e111590fde45686d8837f343449d8d251a4e347468f8a051a220fdc0df40499266012445187bc850f2d1414342ad926202ac156469f991a1a7a391c67b0e451ce622983ba82cb059449c45eb891e0eea143cc81050d103e247840e850f1a8c64a898b0d5a0a1a23fcb1907410a1e4a089dd1695012649982870bd6012423f46e799fe1b9a34fc6a3192a262c34f894113ba19ec57b872387763494229471192822bdc33d8d25081e114e3c485f28807114c65684028db332ac36c4703919a348a37bca7712851bbe53b8d1680a301444a146e780a2345a356cc9b19611a8e64c89268d3f3264658469d8e46244a34dc90f12251a6639189108017002c4884683921e244233dcd59129917ce6ac85f28cf3356c4a646319ab623ea247cd5b0be5046e08d893e8707123c49e42af8706))) (q (q (ReplayFast.packedGroup 6 0x5945958c29108e186c2cb8aab062217ac42281f717461e34370870116d2167c249898b0b8a1a344f889dd00a20bec1dd848f06e61b9c44c8c9516a618c65558ba300be192a2cec93d0b3a24c431889328bd72e8c282823716d22ee461e8ade8b3b2f0449f8643196e33e40b28b2b16320ed449985170b021cac11b863115562ef40eb878d16f217ac2ce8c291746017c0db81f70b3e211c42280d718ee0bbc124898b127234343258c8d0c75192e61e8a068c8713a4223463b93e227741038c95108e2d4a318c6c90c361ba435d462797962bdc1b982cb0776122469089ff0db2323445640d7927a24cc30d86c901ae24c437486ba81af24cc36484e7127e01e41a58627133e0e541cb86f9014e00c43c8841101ae09f2313c93903ae189c49986c909ce18c4685893f0d1a18ec2748cf9196e0594499861b17462cac58c83b50a2e1604395823716d230a43c685971556017c0db81f70b3e211c4228c3d140e157c120898b12820bec1dd848f06e62bdc4ee8c8d13e118ee49f849f091518c649986c909ce1e8c49f4627978224fc3d1893a83af075c49e445388a60f920ebc1d712650f965dc8b5305261ef41f245739212040a0ebcc2903ee2e8c0b28b2b0d92075c5458aab0f1a1b843808b690b3e24dc2b98627127e13a463c8cf917462cac3648a8b15561e34370870116d230a402f82ef16322ef41888cb7108e323424c898b054e100c68587a3127d0a9e5a98c3d140d075e0eb8937069615cc313893f0c620e5c1ca8079014e1be401887910822035c13e41d79262186c2cb40d7854e24fc1a585550d4a020c25e84b703ae29bc06b46318ae624dc313893f093e122a313c5c5127115ce49b8bc1127e1e8c49d44cd985207dc2cf86c902ca2a2c555878d1746017c17781b702ca1b245458aab17461e3402f8cf9127e13a465b8d0d108e30a461e8a0716a60a4c4c58403991a33e449c87bd192a2774103c20715ee34743bb840289232d644238b52886b186c37484cc8773124449f43a7927a10a421a8422825704ac4a4415592760ee40aa813d074d0c864998b190641083e1be83a5041d135e2b984d709a5187e3a7880e80bf2de449a85eb00bd018e07b80330552018a085c9370e9e042a30cc37301121a3468689fe8c1f08c40bd458b88e61cba05dc58b01750fe65de83f88a7f14fc499459987b22cec4ee822b15ee32541b980d313fe0b2c6908489077514fe29f859881c7038c20240f3835a03ca2f5c311165624cc58c8517177a2d3a278c84509e1178e3f487c08b7b2e0c4a282eb0b7a0eea2dfc3730be516f62f985b5811233e44ff455399f21c0a2a3cc950d5a27742a341298fd21f040948b268a8f125444c86f71706100a0f1c55117720fe456f8b6303c630a22a2cd0b00d216bc13c4537891e1b9c1b9451f95ee0dca1f2c98b13ba0f92005c30500151476395800a8a0b065439543e595ee01441f243f98a52017c3c283f889f3323425343d993e21ef442283d8894f089c3de8c95021d09c64028270868f06cc1a341d9926e1eb438241c78a8e24c209cc935093604e40ec81c689330a1c17784f3035511c6250861e848321141204453987a281a207c88b0c3110363a389af07c5081e57b894505f60eec24783730112347c502820713fd100e1b983bf0bd50f961b983bf081d00be01789310c2e24ca1eccc7916a500ae49983a500560df21e3cd21078d0a4e6468292838b14a40e24137862a04da044cd2701110f1e69387b8877f349431843739a4a02221b5cd011a210d5e67f88ce866b30cc3a642fb9a5e19e2175cd2f0cf50b2e69788f2856b2f4435142938eae1a8a143c5bf0d45094e5e8892284932f4449242418eae2492116c63b0eb908ae31d8c82844f2d9c641419b8dba1ae20ccc43d0d4d041e3b6893e81c706640cd402f845a2a54378802f127a089c49d87750f7e24cc28b8b1912720e2439f8433087a129c6978935097e038c083818b01721d941c8884716f234345d18bc10c2e09cc36681010dfa2da45b18aab0af22b4c0a78653107e218434b86430c220f6420085a902820b2c64683eb185230f42398b4505d630cc5be8adf0d821d44595836b06c61edc11583be845b041c3448a7f0dc61ada113c107005e00d449e410781c600bc49d893d071208b449a810703161412083c93b127a00bc1c4822d126a24cc30d8ad30dbe1bac2c78aab04922b3433e84e90cfe089c61484bf0d962c3c05c843d08e632dc5d18b791a5e343454a86f10c2220fc2d686a90d82323434e810706c614b423f8b19093a142427c893919f21c9c345840118f21fc43f18b69009e16fc1204249805e24f42748cb701c624ec1168935174612fc5bc8d2f1a1a2a543788b6312721e8c0c5861107661ecc3b48153156a32342a98b69089a11cc2e6872f06c624cc58c861b093a1424425858f15a631e43f887e30af21bac36f85bf19f209062068286845b1e24499422b92e231e2071c0e30f1224ca112c9330d9a297412486fe837f1cc449b41378bc60de2094c93711e21d64325410b8dae1fa431340e3926624dc3f484a3005e1b3449a8b0f0c36083449d84bf127a0e2423980b908aa1cba017c02f1262185c499406d927e235c47b8876805f24cc366885b01c631e43408a950de22d8c1d98939005e087c36d87b30eea2dac3bd844d0b9a) (ReplayFast.packedGroup 6 0x31e467c80c883232cac21784a106260a4c646854716fa089a094ca950de22c6410587270d32017c499850718522e8c29681db036621840fd87730d9624f4423802f0322017c0b9830905ae04a432a861b15a506465958acd0b46145c2738a8b046e164c2ca893516f2160c0d589391556342c0eb842f036e1a3467c84a106260a4c19141738ece1582094c05f061205cc3e587cd061e18d4094417380be15bc365830913b610b44988129884200041a3412597722d4c10240cb8bb2070a064ccb708a5017e3658309127a00bc49980cb09d2017c49b85750fd21d3c2d985e312e2085440287ff0c362b3459386bb03b220dc13a83a506fa1a5441586930bee103a02fc309126624f410d80cb09d21b2c017805f0fd21d3c2f18971099220143ff861b164e1aec16c828d0dbe064202fc939152a2c6410586f1061224f40658ba31266186c36586c30dfa1c9c11b8b6909d20324614859f159a06342c78aab126200bc10d87490bbe1aec63c8cb7133e211c22d896b01c6017c17782a709261ef44ee8cf900a324f42748cb7006a262c02882fb0776123c1b986e71132323464a40e39266186c36586c3126a0c2449e802f0886195c3238651056e16ac337878102c605cc0b080010e3e0ddc43981bc819724cc0658937025224e2065c93301961b2c30d802f04e21fa42f1821b0f0224e438688f101fe0bd425240cb86121b2c499861b0d8624d45878a950de22c6410587270d1600bc49e821b0e92177c63c821717462b3427385970d762da437e867d0cfe24e42ea8aab01c6116c4b58c290b3e032c09286510cae0f82065c05f01962a5458c820b0de22e8c393868b16d224f449a85d5072a0e5c1a38cf9196e0efa065c5e5025e25dc51c80cb05c10f861c78562842f24c449986cb15150496184893304360b5c52d84ab127a29fc49986cb061200bc221895b0c6624e44b4867f024a28e410b89770b110f1e49886e90ee1038e499802f0ad6038a097c933005e04bc09686650e3e1e3a1dfcd0b152a2c6410586f10dfa167c17784931316250417d83bb091e0dcc57b89dd191a27c21a3c2c50ab50c8e6468c290942157c1ec8317192a2df411342e1985206dc1c7802f06121e3449a893911de342c34688470316127c47a8483191a32dc12982e118f230f408542e192a60b82097c12f005d0b8636b85750fee0c8c1708af4861f076c1a34309978224fa141c6e30bfa1e0a102c2930f7a19e2024c93d009224c42fe8596826b080427f4049809224cc30d828281fb2d64189404981ae2704064830f126e035c3a786eb0dbe24cc36489c1040a012409a87090dd21bb41ae80ab01ae1f942ba8b27061214e407e8bb2864330f42a843178856192a189c8470abd0c3e1e080d713820322173c9f113ba2bdc1b9848f07760efc4a0898b108e0ad2171c4e3088217e20fbcb2b064103263558bd70e7603220eac20107dd047e1df83c70b39035e06b8bc1127d035e2d180d682170bbc08540d781ae24e2085ca0713e22d4c4ee8c950cf5035e06b89330d922a2a06bccf91782323461481f7174605945958b19076a24cc28b85810ec22da42cf8847127a035c555805f036e042c4ca84dd09c611d42338cb7023e211431882530abe262c4f889dd03aa32344228ba302ca2cac58c83b51266145c2c0876116d230a4555805f036e211c2af89f113ba07dc2cf8253131624c449a893d01ae0b8417182e705be01cc529830f0d1a014417d83bb091e0dcc57b8d0b08e61fa425189670d810c3e49a893b1a1a2bdc3bb82fb0776123c1b98d1d1a3e0fd41f483f30bde1f2431541d598ee2d4c31d8c951a1a226434685ea823f035c0858995196e119c23a893d09c613740b28b2b16322aac5de8ba300be24c467c8bc1191a30a40fb83b51266145c2c0876116d2167c423893718f2126417784cd13161a3415387bd192a100c4ee8d0b00a214dc1a589351942328c18c830f062e0b6c189826714a60dec0ea8ab282172e8c0b28b2b16320ed449985170b021d845b48c291556017c0db80d70ed233e45e08c8d03ee167c42383e5108a23c4129810b185207dc5d1816516562c641da89330a2e16043b08b690b3e32344238aab00be06dc67c83e5108a094c06b8935178224f41628cb713161a74346811f127a062c2ea411f9a16250417d83bb091e0dcc57b89dd13e218c42af410b98ee0bbc4f8842b02161a3434f827111e224cc2f886c90c3624f41c4806911de16bc4ba83e1042e0adc08f888110fe199c26b469f9a16250417d83bb091e0dcc57b868116a630f4503410b9266186c49e893b071216bc085469d9276062c2ea43e5974605945958b19076a24cc28b85810ec22da46148aab00be06dc5e081f70b3e211c06b893718f20b1465b869d0d1a0f9449b8935178224f40c585d487cb342c1f28c3d140d1a7649b8935178224f449d818b0ba914de17d88990a6e0eea340cbcb191a325233dc8990cf5192e4a08bcb0c95035e06b85a3126917ae37385ea8cf712545c185eb8dee17aa33cc98b13ba2504325caf70bd70bec2f545bf9706192a244c2eb0b7d0b2e16584888c970dcc4ff82cb1a42122624483ba8b7f16fc1dd40d781ae24f22f5c3730b3b123c1dd40d781ae24ca0ebcc3d123d035e06b861b0b2e24c206bcc8d0b3a075c49c87c50c8632dc67c80d718ee)) (q (ReplayFast.packedGroup 6 0x3562a1884b0936231c462850312c2000c5298a55046208cc06a41bd8d121b8c35b414786c6062c0ac858a827b186c30b86cd134a14f4498883f06c611cc360404980920142065c18b002a00d409e8147027a0aec1c48035097e12344998015060224dc004893911be1d4c2d7861b087a1ba445b8513055e0894462869106862f244038a010596032c2a585490b86287433885ed14860ef20a3c4471261032e37480350e66032c0a381bd148d0b2e49c88df013a106c1b742bb9266005430b82ac827b24cc30b832b1266005430d84bf071224c415682bb027a050c5d3893106560ccc00a843d01bd0aee21e82a70bb2090c1ee8127053d037e06f80ea856f2ae415342af918e2092153ca210f06208a0dec62d03790626125896081df03bc498410d8f521c7c5cf4095821a025202cc2a7031624fc3b2818d084a24ec02c8145005e06240c38169008a0dda153c47912610a3625f8488851301a433a425b92661b342604103926a24c412d810284eb24c44c68adc84df24dc3d6875484c724fc277819684c314ac49f425d8cd2199436a40ef81ee03ba044c945011108de49b8c77108a0fda112c68f0d5d086e0c686891569085e37185f504ba172413182610cc21b1c42642158ec613da107c4430ab107660ec893e840b006400f802100b901de49f8077059e02b403881a3035a121a00ac4e9002907ee49b84ab0b21047608e82ae83c71d9449f41d98eca01aa0e2c385111a08ca06fc1e9098d0376499854f041d02ce06e80df052d022e0c6818b011500ae059893712661bd43d684d1005625a40cc882f105a1b4a0e1cc3d178d06f629186630d8e0c941d241b1926a06c425a41bb8f56200c27a41ab927219d40cc8a6c819724ec2c28935097e0464065419192d60e941be85f70f0d05d64b5837d033217b44b4865c82e71cd4112416589aa009c14b4159926a12fc55a413b927e240c0ba412f83760f5a095c16500a104a661488470da2247a07fc3a11656145c1fc40e396c61b841d983110b762cac4998b190a2e2ef40e240c9926e0cfc157408986d602242a982ca8163020c0f684a90345017e09d81590255005602f893d002a0e2449c89330c3602c416282d1126e237c2d787e9044902c649e80151266186c017805f0d9a1aec1c4893904e61b8c2d789350f4624dc0718a3a80bf24f400a838914fe00bc49c8069126609cc05889370b5e0324496805f1269032649b802f01c609e2058c6cd127a00541c482bb04de0634045c3811269017e3bf8932802b00541398938802b022c00a82c514fe24e4017893306ca1b3440b88ff01c6053c0644015811624e400a893711be00bc40b88ff01c60fc43478691008700bc49c896b025a1c7c4cd89330d9a04ba00ac08b002a2694499401580a224d43088b79005e017c138808b067a24e440b88ff1a162e8c5b18a9512661ce436686170c36053c3298ad303be18544988aab0282263c00a8c8d187a2df402187e901fe173c17a852b0ae204ba021c051108e24d43088b63152a0d9c5bc89e7089e1bc41d985bb16d21ce430a8335185212842af83d90b6e16a414989330a2e2c6401789390d1a31e42388c9509f222b424a894100862e0c1b982cb1a4227fc67c404380a224d43088b79108e2cac5b18a950db2149c021408b8252184404580b116f104a649a80b18f1224ca045c08b058a24dc4228c7717462a54378805116c60ecc02f83670b762da42db85cd191a00e461e8d0b005e24e434689e7089e15444f887390c2a124464a831719f1022e02f808b152a0d9c595893719f2211463b8ba3152a1bc40288b63076616ec5b485b70b9a30f44238d0b005e24cc58c85170b26013c0f18bc7049202c43c483ea81c724dc3a787e9127202ce0ed81fb037d02c649b884518ee30f401789390d1a12442788317191a3252045c93d01160cf424f898f016602c437c8a2d0916063449a86e3013224ca045c9310dd224cc366861b0d75017e1b889370116017c162833d127224cc366898f01c6005431085ab0c920cb2071c653058a0b5c2ad800106f229fc0a7408b9266185c498405f99f224f449b808b00be0b1449986cd05ae156c2218395100222ca045c9311266017c0178409011503264b5812e80bf24dc24f82c5127a24d42458395072e0d1c49b82c5152a1bc40288b6307661b6c3418ba316d2113449a861116f22aa4498847f13ce113c2d48c8d18f2342c01789390d1a24cc58c86cd0bf618541908287187a211c5ac849107b2325421583170bba328465184a70f762df445485410fde1592028c05100be15bc49b87b10fd21d3c37a893880a324f418480c909d232dc5d1805f03b606cc43081fb0ee6211c54a86f1005e24cc58c8507041630a439386990a5a24e434685a3046e163c28b893516f22da4555859f0802013c0db80510d960c2449e89330c361aec36f8acd031a00bc138805f078e267c2b780e30c8e26f415b85a7114e1742028cb2b085e12842af8293025231e415387bd13ba014467c412982e604a43d8874f0bc60a24183828d164d04a60c081b10841032654a86f11632082c393869900be24cc2838c29127a076c0d9886103f61dcc3658847005e2e8c2968129196e2b342d1851709ce2a2c11b818d126a2de449c8aab16d2175434684010b3e342c02781b7032200bc346884706e2) (ReplayFast.packedGroup 6 0x2b5400a40438036010a0c0c18103610a261448938860712fc2bb893e86030d4c00a42ff897e26da112c22500290b8e10082e285f70f0400a40c98192005217ac0510af10b9e02485c5127d0b860c580351319005600a893c824304ac091812102661cd412242d98b6e173205fc0bf005d04be09783da856f0adc1dd42d185a2196a16bccf9055d035e06b8050859701445b18a950de20eca15dc02f0d1a24e215bc5f3006a123a09ec13d127d086e10d893e80ef00d403b4275806a09d20dec1bd127d047e01a811e855f00d418b42a7806a0b9a085c0350215049601a8124852700d41dc428b806a151a141c03505f5081e01a8206850300d4280411b806a046a136c0350ba9092601a8486810f021c49f424588da24fa10bc765127d07de17f893e83bf00d41d44081810224fa0edc035048902d601a80b483a700d44a941d1806a23d20ddcb05127d06be546893e833f00d41a0419d806a122a0cdc035145905f61a4893e82eb0c6c49f414f951e24fa0a6c641127d052601a8554826b00d42984131806a121208ec0351149044e348893e821b205c49f410391b624fa07dc68f127d03de01a84e481d324fc4998009126213a44038585068a120418f893908a21b943a780d1127613941368103042e1c3418a40d1881211da066c3d10371032e2bd81ba8183203c21a40bf8f8a24e205ecb53187a281a01ac035127902a626f84fa80b715ec3d8805a8113010c281406f86c60d743ec404380320074397403b823a0c0a01ac035050624d201ac03b002a0d0c01d8765019624ec47f8933002a24e440b80350112002430d8af1008611942318bc91262201c374841b02ea16e42bd87b10a960432021c0cb127624e404488df0c3a24cc30d868f00861d9405480bd00de1b34545406f819624ec49c868d1a1602244228ba300922d8c58c83b5076601bc36d8b690d3211342e680a918ee30f43088933001217045bc89e7089e2f1c0e98493191a27c455581f70c2a12443408495128232545be8cf90c4d02f6499840504ae14d4454853b129e1342054c0cb127624e440b88ff011200ec499800915e2186c3b280490316005404183c11262201c54586e903de067420d8b07075628040c840898076005449b83c11262185c4994043807624cc00a8939019624ec0be81af0d222e7c4d0893707821ba4498403b974601245b1803b152a1bc41d980cb127624e404a83670b762da42db8b2b0eca23fc4238611196e205c6858933163209cc30d851706ca1e2430b814f03aa164c021872507d62de45558af10b52070c0ed8c2916fa128461e877310c2089c2af82930f7a22f44ee8899092a2e0c0a48088812b24ec47f88171266186c366879f03be195c323865110e216ac3cc403d80960244046849b0e421e7201dc03b0c3624ca01dc7650076201c28985a10fb100ee3b280cb127601245b18611037a2de434d8cf9196e24e43468ba31a1600d44988aab0dc20ecc36d8b69089a092403c8c8d00760d8c1a487d91852239c423859f12662c6406889e7089e06dc61e8a070abe0a4c4c58941007a18540fb8009008a0b5c04a403b8eca24cc3928049174624cc3088b63019624ec0de8b79163203444f3844f15561b841d986db16d224e4498803b0096070c0fb86150d3611342d48c8d19f232dc3468d0b1852211c250855f0526262c4a0803c812b02541bb403d996e1a3461e859880770124124818b007600f4498803b01f603e401a81350d4a07440ee8949086e0a6201ec0cd160d00ee49c80cb127600f401a8931026a01240de824900f2127c138876511fe062c40b80eb01521be401d80eb0092062c07480c1160d00ee24682330956008c0ff814d01ee067c0f6819b026202fc05e81dd0dbe0a741258113025a0a043f6803a829b0a9c03f867681ef01240e881cb07462e8c065893b037a2d8c55586e107661b6c5b4861116f21a6c2268933163203444f3844f0b5200d41248c8d0eca33e465b89390d1a342c0498c3d178e094c4c5894117462aac37083b30db62da44988cf9196e19cc07b82df04d503de63c855113e227742df8899192a2d4c5038725185100f601a8049049224c403c849f0316006400d801d008203dc4dc803d0df20abc00c801d003600f42b38035019624ec02481bd049232345d18b6315561b841d986db16d218445bc869b089a33e465b89390d1a342c2558933163203444f3844f0b5230f45e3828b140e157c149898b1282166430a81f708860532157c48d01d20304583428b92661d943928c288493032c49d89390d1a342c67c8cb7174601240de8b6315561b841d986db16d218445bc869b089a24dc2e6861d0d221a3c1d68847187a30a456f884518ee2ee4124898b128232344f889dd12662c641f381d516aa16fa119c18b018a03544994225859e08220eacba301fe2aac37481b8827b2c641d08b6316562ef429489330fea1e9c0fb40cb819624cc53f86cd0a25032e065893081bf24c405381e70e5a0a2c06f40d58d9a20fa065c0cb027a24dc3d1818b03aa24cc30d822502b21dbc1c48035087a12fc36681df107e230424d81470b5e258412580d483ab08941c48035031610f425f802f126629fc56986ed0e8a185c49881d508e6115424d86c1074e1cfc4b0835908620f3c15b4225926629fc3bf413d897e032c0c5813d1265)))) (q (q (q (ReplayFast.packedGroup 6 0x66c0b68395015a01dc11e801703d608d41334031826209241ca8411082e0ff4195802504f608d411c8251049a0592015c007004e00540578035097a0c7c3a786b1031624cc31484e9088a10dc20b819d065609d430f840d086900760038629126e1f94138874f126624e438a88a9043a095c13789fb0aba1eac13285ed0d9e1b1413480bb09a1001e003893b09d2182a003c097126e01f4499802b012e24dc30d8395072e0e3c01a84e9035600c4015838f012e24dc27481ab0c36001c1cb8015072a273401d8735013a1e443a0874f12620d8c00e403b806a00ac1cb8015072a27341c78097126e13a40d580070316092418f879111d61d043a78931051e0a5402d8434806306c4038893101221ba420d84d10075001e01a818b00560e5c00a8395139a24e41c78097126e001427482d107fa118403e8007012e24dc2138035000a00ac1cb8015072a27341fe803f0bb2025c49b89390e2a0dfc230846b05a2062c1c780a90092106428589330c0a22a42ae83df0cba0da429f88ed08f621fc1c2837b013628840608931018a1f944848a4d0ad2030a003c0d706861e44018803f1262176437488070a1624cc30d81ab0836001c26887130e3a220c39b82ab12ea09f2061c71f026d030649980070196203423740a98c3624ca042c779127233e43468777015100ae27485e908862e8c0608aab019200ac024893316322d8c07f402b805601245b1402b89d217a422180c115562cac58c8bbd127213a42f480150882030421b803512620d74055868d0d4a09d461e804d19f2211c0248443191a025c63b8937108a182c555850506222e8c2db85bb16d224cc30d85170b5200e43a78d0b010a070c5dc89f101860abc6148c950fca097c1d884910d9a2c7c12d802b07d6181c1c040c9831600d2061c015006a001427482e112620d7405585e9088210dc3058d0b083a025c49b884518ee3234061829118a230f45038b53192a0abc67c40c381d609d426380f9092e055c0998a710676030c0b740c189d217a40428097018224cc2228443126e186c37483e30836134449c880704e21d3c30f817313221c4c18f88f902621cd42ab82790fce1f7c43384ae8183062c01a4097806a13a41628097063e0522054c357023d025e2748035058a025c1ca849f0339025e04b800f02b5025e17d8aa9012e2cac28289310dd20c4401a82c509d22e8c00a89cd009228544998b1916c6038c1ad83550c362ef40c587a301fe0b640e8893b071e106c054874f03560302054c035058a01243d18d0b127613a40c581d105260054041849f12660bec4988807187a0cfc63c80c90aa208c411980a912721a341c7851700922d8c67c8c8d174610cc3be886113e20abc64a849107d617fc2b981c70a4102a6054824f086e0842054c01503da02a204bc4e9002a00d4162812b03160a4c0e88397072a273400b8149097a020c24f86a50872093a03ec009126500d601a893280771d3c2c34035926a186c37186cd0d750076374800788361492002c015126600ec00482d3002a00ec499861b000a24ec1c4801d100e001c01a800512760e2416984e90316046407b832b0bd2009c0f44035926a0af4026824303d20f541958127025e063401a80e8803b24c4003c00508e624ea002c9330c360b4c00a803b0e9e001400389350896242430086e3003a24c41ae81e9009a132c1d2825d149a08bc3e7871f0d0a26d431788b2803b24d4484844b0302036c2048984800f01f419582cd059e008c01080150092062c00e849b1266186c169803b000a13a41fd8299053e013408b80db1262037c171839705c217a4211826b0126025c0f581cb01f207e420c829d000e11644dd866d1442198a06dc61b0dd2187c06d407d80420074169801509d224e41fa8cf9004601240c5849b06862e8c5b18b19076a0ecc49985c10b762da42db861b0a2e2cac646803b03fe0e8c00280f70c86342c4988aa90dd2187c5de80ff187a17341d281c30996094c02683d503d201f44ac8117050e0fac07e8b5913e20abc64a810916a50b4e222843d053b2e8c0248b6316320ed41d98933002a00ec00485c10b762da42db8517165624ec646801d004607fc1d18c3d0b9a0a740e08bc704a60c0437482d286030e8c0248b6316320ed41d98ba31266005401d80090b8216dc2dd8b690b9a30f449d829d03822f1c129861b0a2e2cac646801d004607fc002817305a701245b18b1909d22e8c4988aab06022ef463b83eb0aa212444f88c95179612540ae429d8c361d3c00289090c021b8c32c8661009a0e9412e8a4d06c6092c151829c8373325415741958c36065416981b885e3127c31b42eb89361c8215bc363100e010c498407189aa01c41bb42b5908a2d32129cc8d04a50a1e1b187c6850333e44ee842b02bb342c49d893919f21a340ae42598abe0f62129c253056a21142be423398f2323414340cd92662c6430d80cc838324d45bc81c083f70aa4178408982fa02220dfc363100e26e201dc9370106127c162833f0075063e3f48273037d05ce30f8258823324ec140893b097e050c08c416b8bb2062c24f8b07119208ca08ec1730239049663c812482bb25040ae4071802a02b4038415d8a3e0a0a0adc013058a127c274818f0335005e0b5815b02b90046008801703f50a0e15b828305d504de30d81368363) (ReplayFast.packedGroup 6 0x1dc0c6818b126a1b8c36686be80ef007449b8933127a0e2424f8077012e16b40ed8249000a186c024877f1096054c04e4097897e24d4499861b0efd00d60d9803480ef24cc4988097097e01da04bc005127a16b4067404f92661b3452f401d927a02a44998097003a10f41748789126900d6499861b036a1b34132401d800a24e449d868d1a1630f4423804916c602a44038aab0dc20ecc34c893d003a16ec499800901c6113448f8b1916562ef428b8845196e2e8c0278035178e0fac07e8c8d054e33e204bc0491266027c03d89391152186c24f80ad127a027c499807b0152201c498843d012e00d449a809d031612fc3d1808d08aa208c16f80a5079e02ca04bc93d087a24cc49c88a90156025c26e84e3013e012403d861b0152201c4988363093e00bc057804705321b3419481a30a1607ac31c8a2f073a12ca057c09f005e0e440248933127222a430d849f16c2142c12d40ad927600d449a818b03420eac12d40ab800a027c499807b0c3624f4054880712620d8c3a780ad0092127c1c4839111de182c13b850f008e2d84055811a815b24ec0568939126622a4024849f0316068c0d086dd07561302056ca29007d02ae04981a08153001424e409f800a24cc49c88a90c3608743f2874f012e13243ec874309661b3452f409d927a051c49a409792721b3c1a740359272001412f861b0e9e00d203ec005196e33e44c5815d056a277201fc935089600fc49c4077926a1b8c002893d019e204c31282b10b5a0c7c0c0407197462c6455583a1126601245b187890381016e42383d8807f17fc202403b970625142da8282806b28a423b403198521442013c04916c60c145d182d8804b0d44031401d86221e541d040178dce1ddc30c8282802b0acc02083590a1d004e248828a800b001449e400795ee0ad44ee4005806a13a4009893b071212fc00282d10269001649c800704e60012003c01312760e242748939087a24cc4b48100800b00d4009893b097e13a41c48bcd126e067c39a84d10afe00542748005006a001c314801312760e2425f804903162f3449c819f0e6a005c49b84d1068608c44e3871314a60df41c2837b1586092c00e893101721f2c301401d900e03c200bc93709a20d0c30484d304de08c438a83af06fa294c1c285d902aa0dec04f80a31442069c36e86ba8027004c17d893112661b345454013926e21146468c77174601245b18b19076a0ecc49980070d6217042dd8b69002e2aa407f8b2b177a00d40098735033e007419089f10c521ba420d861f0b6e16a401c85df1a1633e415780251929005e0098735006a01240c58007000a0054055822506ba005c1ae80350092089449b801d0c3e24cc00386b10c521ba420d80130e6a2c641da85c10e9e062c5b18ba3002a0dfc0078939004e07040188cf9075600d40248937000e1ac4009801d126618a4374841b1272187c2ef8735033e342c5d18b6316320ed41d985c10b762da42db884518ee32342d480390d9a084c614884705de27c41578c9516a630f450340318832073c0e6802b086a2e4418f82190262105c0f340178362005c0988093083217640d480f28057080c2f68190804f102448a40259266001c314851700922d8c5d1802507d6171a00ec049006a004c39a819f1a162e8c5b18b19076a0ecc4998007126e1ac42e085bb16d216dc4228c7703160054646800512622aac156822506ba03fc2ec85a9083200e404980171272009c346801d16322cac5558bbd174624cc0248b6301fe005449880ab006a067c49b874f18ee062c00280eb098e03d41c3802b1262005401a80ab1266145c0248b631746039c1f58c3d092100ae09880c5071e180448489a9031d00761908c9513e20b5a00bc4e909aa066a009cba300922d8c58c83b5076624cc00389370d6217042dd8b690b6e1d3c4228c77191a18a4274801d1852211c2cf8039127233e4009801708c200ac55580ff05de27c42158c3d140e2d4c340815d00d216bc144809d031d005e00e89390d1a33e449b884518ee32340248b6316320ed41d98ba312661ac42e085b70b762da4614859f0072211c01a818b09d2005407b84471a162aa400b402b99f224e458c83b51266170449b804916c632345d186e90836187c01281c10a8a1a3449b884518ee01245b18b19076a0ecc5d189330b8216dc2dd8b690b3e00e417789f1055e02f464a4025900e1ba43a789330c022424068825d1601005e07f82ef017a27c40dc4013803a24e402480150d4a0d0c49b874f006a062c4998007000a13a400b8013001e0e5c049819b05c204c420c833306560c7c25e81cf035a17640a580ef0006294c0df80330c3e2644118827d12d60b5200bc035033e007400a800703160014018801d009200543528343000e24dc35880350316001427484bd096e00ec01a84bd063e24e402480150d4a24dc3a7818b1266001c00280270056005c2f6850b03ba17644ac800314060ab200bc007004a005400e83431266005c00c801b14a6183c3794017926e012400a801d0d4a00ac0038027004a02bc01a84b7097a0c7c1a1874f0d62062c499800509d2005c01a84bd063e24e400a86a5126e1d3c0c58933000e18a4274846b0656108c4b4842902f609d417b86e90c3e1b3406e4017888e005c498871b0c3e10d40f5838700b900ee26a8167033a)) (q (ReplayFast.packedGroup 6 0x3a2075c8470abe016a074c0e30016113c58582f4807b24d40a280e31262012c49e8473087e01a401780dd082a00f400c8449079a2aea073c2bb01ce1bdc14183730dce33e2073ccb709e62a542c9800b089e01445b18b5d0c2a12443d0802881c7185c49940df800a078a06ec00509d502fe00280be81b700140904095800a025449f40d9800a04f2044c0050111035e002821a81ab00140ec40d3800a098a068c0050379033e00285bc80db001403640cb800a1c8a064c00508ad030e0028106801b00140064087800a021a060c005048901ae002806a817b001410b40bb800a109205cc00502a102de00281f6816b001410f40b3800a11a2057c005027502b600281f28103001404040ab800a08fa054c005032d02960028254813f00140dd409d800a06ba04bc0051521022e002817c810b00140ba407d800a053a03dc005029901e6002865a80ef00140f84075800a0cba037c00504c101a600281e280c300142864049800a044a01dc005021900c60028102805b001450f402b800a2222013c00501f5004e002860c802300140178939021a13ac5bc850d020e0f2c2cd400b800a24e40288b63152a1dd44f3821f16f1001600289310dd21e7c4994005926624f40058009127a002c00289370022110c02580130f1224d2009c93d0016186c02281fd00f21be405b837712de19bc09f83ab02f219b41db400580922d8c1658683152a32340058027127a004c6148939005a25f4314817702c605845d189330eea09cc29685bb16d2211c358802b126e31e449e8005093e1b3404584ab04920c7c0098c29108e0aec0138939196e1e2435d89350ca2195c1648d0b11b2256461e82a900aa042a016c00b006224d40fe818b005e24f449c844300960b8c499803b0712133c1c18145097e01d43c9866f09ba10a43cf80610b5a04e404882e915720024139861b0d9a040432384f506b2142449b8a5f0c7a0a8447387a315da0dd408283d309560364016403b802630a40138847000a01245b182cb0d0600c436d891b126a18445bc8a950eea279c5ea802b196e33e44c581b7191a05744ee8259187a281a018c789126500ae2cf81b704a5002e01d802b00de2aac002804916c62cac005801318520c140188a9506ce16ec48d893d108e00bc0138939196e0e2421e8069083e167c0db8933163233e42198ba30a2e1e2432786cd0b260404139893516f2022c1f588610c2212fc0ac8455094208b434b809d00e20fb424e898b045631e427c8029191a2ba4042406997462da2015c07700561e24499402b927a062c01d84bf0b5a01a449b87e9005501de49a8789126501a6018802f04e201240c5803b02b224f425f85ad127201a421e8629002609b43d1841302a6126c04e827f0a1224cc57687f10fc60624366879f14be1b7c322866b0c7e26f41b6887c80b7323402d403b965600c454a8b190b2624cc28b80131852009c002804916c60c141b385bb17462da40db88470016246c0eb8d0b196e30f4503855f00e21e241f58b7d191a08ac2538c950876034c01d406f8dd21e7c4994031926600c4374879e80632e8c0248b6316560c1455583110b762da4018893316322ef4366861b011601bc03d874f0fd201f43f4874f127a11cc02480770f12142449a82b7097e05aa03ec789005501ee0098c29004e06dc4238c3d140e157c368859f00e2001449986cd011624e41398cb7126e31e45a98c8d19f21ef44c589dd0f12004c4238027185230f45038b53192a33e41a58005009224f421e861b12722d8c65b893507d612fc3d18b7d01aa1aa41038029115a00cc686808509b6224a037c0131852009c0248b63060a2aac18885bb16d206dc4238c3d140e157c368859f00e201240098c2916c60c1418885bb16d21b442cf806e805724cc366808b0c3624f449a84bf0056142441f809c80ef004c1a58049093e24f421e838903b6077c21180b503a612ec16f8a5304d607ac1788b0703c2140a038c241046501be49c893b0d1a342c0028049002630a40138b63060a0c442dd8b69036e211c61e8a070abe32dc67c807d024900fe24a803a8063145c4994027804e01c2015c9370fd224cc30d818b127a24e41c484bf0b5e0472013c58f1265007661e8030802700743f78012803b24cc0c6818b126a1b8c04c4013802624cc30d80a50c7e025a009c939000a007449e8013063e16b403b893b11f224cc454861b04e2150412d804f004e117c3cf8833107a19142b140278cce19ac2a684b30a5e174c2eb87da803b01dc49d8013127a0c7c2d6801d000a272c49c86ab10961cf43cb83c8803b24e400e89370092127c01a893300f6186c03b802b1275004e04f807712761c7412589330c3602941d280130c8a025a009c0a9000a012449c801d006a24cc03b893b04be186c052866510c224f461e851716321a346858c7916c632dc264873b191a004c03b893b1266001449c801d126e012424f861b014a132439d803f0e861cf41a586670cda19ac45482711036179c2b1851b11021b743678269096614bc40a884b0b961da449880630815004e312852112622aac03785a5174611dc59583a1177a01c4071802707d6154401c801281531b3411d402b86fa099401582be814b24e44998541009d027e499854100ee24cc49c88d90c36013c32280978f3e24ca03bc9330c36) (ReplayFast.packedGroup 6 0x7649986cd10b5004649c80a500d224e4008818d01750046002800b001e24cc49e893900d61cd46468b2b16320ed428b85810a3a1cac06486db0c2202cc5b18b7913ce2f5422685cd126e020c63c801d0c36211c61e8ba3019a07541f58bc70aa2124412987bd192a008c0028933127a24e401d801d0c361b740f78021087a00442814023804a068c30981cb0045009630b80208047001421e858b0a060d641b08717050900860028cf908560a040ae8cb717960ab40ff401d800a24cc0058939007633e45958b19076a145c2c0872b0a3a186c3088c3d0632073c04680bb031a004c0308b6316f21b6c4f38bd5089a173400e80a51271007649b8c7901be323406e80390ada1b745d180cd03aa0fac2a8849113e232542158bcb02ba12c437686ba801f24e4002800b127a00345958847187a00ec007806905ce029403580ad16c624dc63c8735013e176c182822904461b6c5d18b69089a173400e801b003e13cc0e6813314e20314058867706ee24cc58c80cd03d6026c5058623011e186c0ea83eb039232dc5e385510922080412987bd050210f425c83cd0f490076499803b127a003400780a5126e01a4035822904460b9c39a8c8d015a176c5b183050db62e8c5b4844d0b9a31e405d8847187a186c0ca81c1178e15441298ad3000a1bb435986e9002217641bd84150cee217403f80a68023001449e80630066014c01282ad196e00441ac8361011609f421984290862044431c4011800a018c029804101ba24f40218393050217dc203400f831a1ca405c8223126d0036002800d0f21002e0058005127a24e4221889d008a08c403480c9014a01ac05d89370e6a088c02c8023001e00140fe801912ce105416d813f0d69003e00881ed000a24e402c806900d6027c39a80a5126e037401d8443009604ac04e856d040a29c42ec800f05d6019c0018033038a25ac13f8433010d0046002893900b201a40358735014a24dc06e803b0886012c095837b0936003c175800300c600cc0fd8183038a25ac13f835906c2044432f400b927a24e40178005001624cc00489370022294c03c80c90076110c0fe86dd003a058409f81870c360ce43368a5f01ba01ac04b80370e6a01ec23e8414803b00140058933001230f4008812918f201e4064812b16c624dc58c83b507661b6c5d18b69003a08cc0f681eb00e6294c041804503fa012c2568cb7191a01ac02c873505fa00842ec803f063202344f884b1050100fe002804b00420114095837b018a13f402f805708ba2b92017c005001624cc0088a530076002449b808300f2012c09580dd00d601642b687350bb2008417e4023800a07f40e684fd00f62eaa010c0230042045c55d4011800a00ec0048937088601e4025812b00221b7406e806b04be025c02c873500de022c1cd81e903f62aba008c00500f20324041804503fa04ac008813f030e1bec497800e8023001401d844300f204ac25680dd00d601642b6809d0142073c175884a801f126c045834c8017001449c80b701a9001649c80b5017e24dc49e800500161af4071893106ba10f423982b9005e24e401d80dd126a1a842ec807101c624c449e800508e6002c15c8051126a17641af80bf126e0cf4023835d0d7a10f449c802f001e050c0c3893310460194366861b078612e414b829f00220a9419b84e1041a035457584150e6a00fa038c72d012e06340324047817e24dc002893d0016038c4988051005e24e401d80dd00f20b1c16180ab0e6a0ae4239843d06ba032c057818d126a0d7c2ec8065052e0a7c3968047054a0e340a1882300220cc41e184b90a2a1cfc0498717034a03b406385b080cb038c498802f079a1a1a01fc12302be031c0d2401181c624c407280e102e1001649c802f017633e405f8ba300a22d8c1658a9500ca0d9c2dd8b6905b231e40088847187a0184024802703822d642488bc70aa200f43de842b1266057401f84f916fa001449c8141127d019600580e3126224f40178939007603743c58933007f1b3430d86ba802324e4017803f110622143b9800b01c624c41ae893d155601445b1803b01ba2a545d180110a2e24ca008c06516561e2c08a844303f6079430a80110d9a186c35d401196360044193403f927a002c0718931005e24e401d80dd025a083c595803f09e6019201fc02f0e3a092c49e80e3126224e401d803e80cb2e8c0718aab00a22d8c54a839f09da0fac58d80610dc6026201fc58d0ee60a8c0cc8960805731e42488b590f7a00a427c803e801724e40158095017e30f4423805116c60b2c3418071185224e405a86db1236247c63c800b126a18445ea801d04662de40158d0b196e2a545d1844f140e2d4c3de89dd092a033c0148b3b00ca1852015c02b185201c6034802f127200ec06e80c3012e009c18e402b974601445b182cb00e216ec65b86830a5a03bc0158c3d140e211c48f8b6915be03ac01e8bd280e3038c5558b19074100f62af8070805730f4015805116c600bc49c82cb152a2c6410585bb16d2029463c80e9140e0bbc02d402b805602fc63c402b927200ac30880b5126900ae49c802b016a2de2015c0e71656038c498804b00d200bc49c803b01ba00ac0c68933127a10fc05a86cd0c3601f401e8ab5098a0f34048829706c61aec10a86470b5601ba073ccb713ba2c6407340ef9632))) (q (q (ReplayFast.packedGroup 5 0x6c06084b9098600ac0028013031a018449a85d901620d2c041893b05f20b9417980730ff608244b38a6f06ee0dec00386fb196e07ac1ae8a628057068c00a86dd16fa0e641138c95004900a667c842b06fe24c4499861b0026018449a818d127231e44248c95002e008c014800501060dfc65081ff00aa0b741cc820905821b74185402984e60092011c0050696000c529802505da328200dc013003a24c406b893d087a0004499861b00c2063435489e30035005e0028c7910923254498842b187a211c49a801516fa22b4087802b002e32dc36c82ad0d421af40ff813306ed002e0028069187a0dfc0008c29002600244998517003a24c403089350c222aac06c818d19f224e4595803b0152029439a893718f2002c1a588490266003c64a80b7002a17842568b7d0043005c65b80288003002459580610bb6004c5b183050db624d43088b7912662c641da85c113ce2f542268517003a24c455580d90b52186c0138049127224f432688a90042008c68680010a6a0ec429d8c3d009a253c21e808b005e24e43f287150a661d2a017cc790aa221841198c3d126a33e464689f10856009464a8019092100060138049127201d403b806f010a00bc0248027127201dc00e8061126a0084037808500ea008c009818d127a000400e89310092009c3268080800300c40028931087a092c49c870b000224cc45482ad0d422584396838d028607d41eb82ff024e1cd42ec80350cee2c2404340318092009c03a831c805f24dc01680ab0f36095a012c00519f224e45e58af7002e251444c8283196e0dcc1568b42804724cc49c803b0092009c326861b017a1014054806d04e214ec0188193004500860138021126601bc024864d0a7624e449d803b0c3601a40c980a900da09c401880238a9a013a010c93904be24ea00fc937108a323463b8849192a2f2c00b823700322df200ec6171265006e002834b010624d4383800b127611cc1bd85d900ba259c04680b109620c3417681f90402099a003cd0d1276018449a801b003e035c1fa8941000e0a3200cc9330c36034400ac9330a2e2d8c5d180cd07d5002e002834b002100260048935016a24e2004c009126224cc3668a8a8013001400e818d025624f40048937001624ec21f806908e6008400c801b006624cc02180150d9a018c15480890c360d840bf8185030609fc21984310e2e0f1431c4021800a012c49d8473028a10fc0958083008a07f4030818d004210542ec838b0a32091c0b4829b01620d841ff84b901462f64517400b800a002449b834b0015002649e800912650086002814503fa01840c684150442035c04780db06ed) (ReplayFast.packedGroup 4 0xd2c0068027000e01d402487bd0006034c0528011001e1cd405b8c790266323400a84ad192a2df43ad80208007004c00489330a2e00744988061126a184455580d9000230a461e8a0716562d8c18286db16f22c641da85c113ce2f540db88470abe1ef449e893919f206342ed844d0b5200f4005800d0092001c03b802700ea24ec6868c8d192a005c0048b2b127233e40098061003a24cc28b89350c222aac06c8001185230f45038b63060a1b6c5bc8b19076a17044f38bd5036e211c2af85db089a16a401e800b0092001c03b802d108a0c0c01280030035005e00b873500460bfc00d400b98ee21243de842b003d001e00088470026018449a861100122d8c18286db16f224cc58c83b50b82279c5ea8517003a2aac06c8c29036e30f4503855f00b6001464680690026018449a861100122d8c18286db16f224cc58c83b50b82279c5ea8517003a24c455580d9000230a40db85db089a16a44238c3d140e00f430d8cf9127210ac005893b000e0ab415b80630fa619b436684d8800f001449e80091656007400989330a2e24c403089350c222aac06c8001108e2d8c18286db16f22c641da85c113ce2f5461481b7187a281c2af85db089a16a401e8c8d19f210ac005893b1a1a24e400f8029108a00b4041847300d20dfc30d818d0bb2)) (q (ReplayFast.packedGroup 2 0x7455580d9000230a40db85db089a16a461e8a07108e00f42af8cf9000630a461e8a07108e089c00c8b7c80071ef42158005000224f40048b2b127233e40c6801300c2007449889330a2e24d43088aab01b230a461e8a0716c60c1436d8b7916320ed42e089e717aa06dc423855f0bb611342d4803d0016) (ReplayFast.packedGroup 1 0x21c3c42d40018026018449a861100122cac5b183050db62de44998b19076a17044f38bd50a2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088040000800800024000000000000100040a4000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088040000800800024000000000000100040a4000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088040000800800024000000000000100040a4000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 74, 77, 79, 86, 100, 154, 157, 175, 187, 206, 215, 219, 234, 250] 0x4000400088040000800800024000000000000100040a4000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
