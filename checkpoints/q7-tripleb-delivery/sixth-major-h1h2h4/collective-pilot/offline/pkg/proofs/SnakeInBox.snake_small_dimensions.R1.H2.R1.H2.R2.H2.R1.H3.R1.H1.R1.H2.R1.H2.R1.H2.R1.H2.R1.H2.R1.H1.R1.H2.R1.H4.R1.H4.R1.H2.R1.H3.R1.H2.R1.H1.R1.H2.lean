import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee39c6b877)) (.fork (leaf 0x19a2b44688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xeddd43a6)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb7d68236)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x139842)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17627c4e89b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1328b4)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd5da4346)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b66f280)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x79072)) (.fork (leaf 0x16a2644a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfc5f13e0)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc7d8830e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12fe5827a)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2844f897) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1358ba)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12789e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x104a07) (leaf 0x145e84286)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 17 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 2 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16224447889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf55e3258)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xc0d7a2f2)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x13b8c6)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023e440879)) (.fork (leaf 0x17a2744d895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10d613424)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdcdb224a)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1428d4)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1025fd3f8)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x122814)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13666527e)) (leaf 0x1be36c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f63cc6d8d3)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11862926c)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xe75c7250)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x110a1f) (leaf 0x14be9028a)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 19 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(conC h 7 (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2444788b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf15db256)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xbcd722e2)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a8c4)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xde1ac2784b)) (.fork (leaf 0x17627c4d893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10ae0e264)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xd9dac248)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13de744e6)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2744a815) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xff5f73ec)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xcbd9031e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13365f4bc)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba354668c5)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11562326a)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xe45c124e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x20220438841) (leaf 0x148689510)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(prev h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x7)) (.fork (leaf 0x12e25449883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf95eb25a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc4581300)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12be50278)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba3544e895)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x110619268)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xdf5b736c)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x142e7e284)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xea1941a825)) (.fork (leaf 0x1422644a889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1318b2)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x123816)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1386694d0)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11a804)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11c63126e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14685c)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 20 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 35 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023e4748d9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148860))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12b826)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb9d6c236)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12263d272)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x20230440841)) (.fork (leaf 0x1b62744d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xd7da8248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x141852)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2744c895) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfe5f525e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc9d8c240)) (leaf 0x15e2ac4582b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13e84c)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1722dc5a8b3)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11462126a)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x144858)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [87, 69, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16228448889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf75e725a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xc2d7e23c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x129e4c276)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1422744681d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x10e615428)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x12681c)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x141e7c284)) (leaf 0x1fe3bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13225c4a889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1035ff3fc)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1376674cc)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb1d5c2b6)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11a62d26e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x18a19422843) (leaf 0x129822)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14ce9228a)) (leaf 0x3e83f07c0f51c83505a074))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 38 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 50, 98] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 6 (by decide))⟩,(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12c8a8)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11d88a)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x125e44274)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xda1ac32863)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x10c611266)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xdbdb024a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13ee764ea)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x130830)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xcdd94242)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1346614c0)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6a8d3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xe65c5250)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14968b514)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 40 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x5b036)) (.fork (leaf 0x16625c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfb5ef3dc)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xc658523e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12de54278)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2b7))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11161b268)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe05b9370)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x144e82286)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b22844c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x106605262)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd4da2342)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13a66d280)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb5d64234)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11e635270)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x12a8a4)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15069928c)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 10 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee35c5b877)) (.fork (leaf 0x19a2744888d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee5d53a8)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb8d6a236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12163b272)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e2744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x10960b264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x124818)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13be70280)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2744a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfcdf23e2)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x120810)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x130e5a27a)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1622bc568ab)) (leaf 0x17e27c4d897)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x113e2026a)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x146685286)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12d82a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x11e80c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x128e4a276)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2844e895) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10de14426)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdd5b324a)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x14167b284)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xea1541a815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x102dfe3fa)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd0d9a244)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x136e664ca)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb0d5a2b2)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13783e)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xe7dc8250)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x14c69128a)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e27c4788b) (leaf 0x149862))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf25dd256)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbdd742e6)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125643274)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xea1cc2a853)) (.fork (leaf 0x17627c4d88b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x133836)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x12589a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13e6754e8)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x18620c21803)) (.fork (leaf 0x16e2644b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xffdf83ee)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x121892)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x133e604be)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c668cb)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13683c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1288a0)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x148e8a512)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 40 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x4e01c)) (.fork (leaf 0x16625449883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfadee25c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11f80e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12ce52278)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x110e1a268)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdfdb836e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x143856)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b22644a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x105e04262)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd45a1246)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1408d0)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb4d62234)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1388c0)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xeb5cf252)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x14f69728c)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44680d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf05d9256)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbbd702de)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x12363f272)) (leaf 0x3b03e0700d91a83204c058)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10a60d264)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xd8daa248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13d673282)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfedf63ea)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xcad8e240)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x132e5e27c)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3cc5b8b3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114e2226a)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xe3dc024e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x2022043f861) (leaf 0x147e88288)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 32 7 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(inc h 43 3 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x5)) (.fork (leaf 0x1a22c448889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf85e925a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xc357f2fc)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13c848)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1348b8)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xdedb624c)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14267d284)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xda19416825)) (.fork (leaf 0x1722644b889) (leaf 0x150870))) (.fork (.fork (leaf 0xe214426811) (leaf 0x103e003fe)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd259d338)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x137e684ce)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0xb2d5e2ba)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11b62f26e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe95cb252)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14d69328a)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x110a1f)) (.fork (leaf 0x12223c46889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf45e1258)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbfd782ee)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x126e46274)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xde1ac33863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10ce12422)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdc5b124a)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13f6774ec)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19222424809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x101dfc260)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xced96242)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x134e624c2)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b8d3)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11762744c)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe6dc6250)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x149e8c516)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x6704e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xfbdf03de)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xc758723e)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13d8ca)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f636c5d89b)) (.fork (leaf 0x14227c4d897) (leaf 0x2bb))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x111e1c268)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xe0dba372)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x145683286)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e2744d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x107607262)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd55a3344)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13ae6e280)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb6d66234)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11f637270)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xed5d3254)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14785e)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2744888d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x107147) (leaf 0xee5d5254)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb8569236)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd219431845) (leaf 0x1398c2)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1b627c4e89b) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x108e0a264)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd65a5348)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f4dc)) (leaf 0x1de39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfcdf225c)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc8589310)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13065927a)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de39c578a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11361f26a)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145e84506)) (leaf 0x1f63cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023f4768bd)) (.fork (leaf 0x1a224447889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf5de4258)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xc157b2f4)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x128649276)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ba2744d895) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10de14266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdcdb2362)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x140e7a284)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x102dfe260)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x122894)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x136e6627e)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe75c738c)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x13224444809) (leaf 0x14be9051e)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e27c4888f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf1ddc256)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xbd5732e4)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x124e42274)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xba16c2a853)) (.fork (leaf 0x1b627c4d893) (leaf 0x154878))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10ae0e41a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x12581a)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x13e675282)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x14620c11803)) (.fork (leaf 0x13e2644b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xffdf825e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x121812)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x133e6027c)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee39c6b8c7)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x115623444)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x128820)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x20220430841) (leaf 0x148e8a288)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x87)) (.fork (leaf 0x13625449883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12e82c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc4d82302)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12c651278)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x110619430)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdfdb824c)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x142e7e4fa)) (leaf 0x1f63d4798b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xee19c1b827)) (.fork (leaf 0x1722644a889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x105603262)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x123896)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x108a0f) (leaf 0x140850)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb4561234)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xe619431823) (leaf 0x138840)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xeadce252)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x19623445883) (leaf 0x1468dc)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 35 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [122, 125, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15a2744680d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12b8a6)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xba56d236)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x122e3e272)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba15426845)) (.fork (leaf 0x1b62744d88b) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x109e0c416)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xd85a9248)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x1418d2)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2744c895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfedf625e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xca58d240)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13e8cc)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x114621440)) (leaf 0x1ea35462895))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe35bf37c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf7de825a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xc357f23c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12a64d276)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2844e81d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x134838)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12689c)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x141e7c4f6)) (leaf 0x1de39c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1422741081d)) (.fork (leaf 0x1422644b889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x103e00260)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd1d9c336)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x137e6827e)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb255d2b8)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11ae2e26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1298a2)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14ce92522)) (leaf 0x10f1f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 41 5 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x11018f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf3de0258)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbf57723a)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x126645274)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xea1cc32863)) (.fork (leaf 0x17627c4d81b) (leaf 0x15587a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10ce12266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xdbdb035e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13f677282)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15222414809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1308b0)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xce595242)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x134e6227c)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11762726c)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xe65c5388)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x149e8c288)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x6604c)) (.fork (leaf 0x16626c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde14427847) (leaf 0xfbdf025c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xc6d8623e)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x13d84a)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11161b434)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe0dba24c)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x144e82502)) (leaf 0x1ea3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22e44c889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x106e06262)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd55a3246)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d4d8)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb6565234)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11ee36270)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xecdd2254)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x150e9a28c)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2b44888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xeedd63aa)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb956b236)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0xea19431845) (leaf 0x121e3c272)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762744d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x10960b414)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x124898)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13be704de)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12f82e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x120890)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13165b27a)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17a2ec568ab)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x113e2043e)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xe2dbe37a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x146685508)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1a224446889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12d8aa)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11e88c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12964b276)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ba2844e895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10e615266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdd5b3364)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14167b4f4)) (leaf 0x1e23bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1035ff260)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13766727e)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb155b2b4)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xe7dc838e)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14c691520)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e27c4780f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12c828)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x11d80a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x125643484)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x20238440861)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1338b6)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xdb5af24a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13ee76282)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x12222408809)) (.fork (leaf 0x1ae2644b893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1005f93f0)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13466127c)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c6a8d3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xe5dc4250)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14968b288)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x4f01e)) (.fork (leaf 0x1a625449883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfb5ef25c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11f88e)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12d653278)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14227c4e89b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2b5))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x110e1a432)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x106a0b) (leaf 0x144681286)) (leaf 0x1ea3cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722844c889) (leaf 0x151872))) (.fork (.fork (leaf 0xe615429813) (leaf 0x105e04406)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xd4da2246)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x139e6c280)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb5563234)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11de34270)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x12a824)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x14fe9828c)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13e2444788b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf0dda256)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xbc5712e0)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13a844)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xde19c27847)) (.fork (leaf 0x1b62744d81b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd95ab248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13de74282)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xff5f725e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13365f27c)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63cc5d8b3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x114e22442)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xe3dc037e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x20220438861) (leaf 0x148689288)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 33 0 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x85)) (.fork (leaf 0x340580a012223846010) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf8dea25a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xc3d802fe)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13c8c8)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a2d44e895)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10fe18268)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdf5b724c)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14267d4f8)) (leaf 0x1ee3d4798b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x15a29416825)) (.fork (leaf 0x1b22644b889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x131832)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xd2d9e33a)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13866927e)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb355f2bc)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11be3026e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xe9dcc252)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14d693524)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x14224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf4de2258)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xc05792f0)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x13b846)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c440871)) (.fork (leaf 0x1422744d895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10d613266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdc5b1360)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x142854)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xba1340e80d)) (.fork (leaf 0x16e27c4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1025fd260)) (leaf 0x3943a8670cc1963084504a))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xcf597242)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13f8ce)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x117e2826c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xe6dc638a)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x14585a)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 19 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 23 4 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x6a054)) (.fork (leaf 0x13a2644a893) (leaf 0x14c868))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xfc5f125c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc758730c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12f65727a)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x14227c4b88f) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x111e1c436)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12781e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145683504)) (leaf 0x1f63cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x720dc1a833)) (.fork (leaf 0x13e2744d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10760740c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xd5da4246)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e4da)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x11b806)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11fe38270)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xeddd4254)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1478de)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 21 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x192641c861708be167c2ad46478ae214dc28185548c8b0cfc44c83428c6b0d942ed43dd86d60f72317cc6d04fe31ba316cc3f18821e743cf82368c5708dc31c86d68c531d6c25c462788ce20da312cb9b1761188e60482791815179e64785e68c3f0ba41be45f78b1a32622f3c58d192d178629b851909f9177e26884ce8bbb07ac0f9868489a322b426845db85c20cfa0eac55303aa15422adc55b107116e62dc88348b8f11f421e45b98e92152c2a3852e8b5715c42818558865f30fc1978c408b53320c1d38c848b1b324c1418c948ac7196c31986308ab71fdc28e85bc8a9b167c2ce82328a5f14bc41a454b906a17e424084b08a93122425845478c0e04a40ce45338aca23142b3452f896222dc2574189831208da294c5250a0a14241198527846e196c31986868a4b1544462854e88ab20d42fc845488df11bc41f4249849220f2291c6370d0d115641a8749091a12c210ec21d08a9146e20385750ab1145636e82070dc5141e41c87f90b7913f611f85930a0a140227cc1af0252068227bc6410db912e637288d30dc512d629b8452895b203c3ee87a3104911ee41a8075035e02e223cc76b0eda08ca23bc4b5106911ce3ab8759109911ae376846a88e309ec13e823088df10ec369846b8de208da234c4b91069115610c823088a714643b6850088a315bc461856888831f9c3ef8380887720fc367820d0da510de13b8275046110ce1268253046910c66598cc2885b0f14586442b878a2c2a214c3c51611109e1e28b0685830b04511442385822882210c2c1143d107e1608a1c883b0b0450d42d785ae285220dc2d71425106616b8a1088230b5c507440f85ae2832181c30313e9102e18189f287f70c0c4f843f7860627ba1fac30313d90fce07189e487e30e644c743ef873226321f6c39913150fae1cc898887d3036c4b4435f86be25621f3c35f12ad0d9e1b3894a87730d9c4a442dd92760ee416e892c87cb0ee449443e3842a0d221eec36d07b3144c2b643d78ae214242ab43d5963e190c59043c59602093c581439b8b9617342e785d1046e0dfe34b869b10990d762ab88a70aa90d3e4b0896300f3114403c883e860727a411f89ea85af282428f8a0a859727dc43789f8858f289429e8a268583285c1348a18856727544e989a910d626aa071c0e3137e2742071c3c501c60e644c8830713060dfc4b7835f12be0b2c16382d706060d3c16082b3198232fc47742b3856623f2160c2c112150d3e1a7891486070c0c49142d785ae24ca163c2c712850b2e1ae895081c70e6418380db06be0d9c4d289a7132a263c4bf898112e625ac4ac894b07360b74165892b125a249c48d80e312310e6e49d839b126d0f161cc830701b626ec4de89a913560eec4d0898f130225a44b0886312c50eee4d589a9132621a44ca43b98772245c11d891887730b2c48d439b898620da1ccc98504ce261a183c0db06fe25b206dc39907360c1c16e82cb127a24fc49b892b125a249c48d80db12310e6e1b3894c87330d7c4ad437f86fe0d9c1ae894e86ff0d7c4ae4367928a09444a3435f92a608f44aa435d858e0c1c4a042c785ae0b1c49842d786060b5c4904303869e0c0c489434f869e0d7465f8cbd11d90d7615988fa869f0b044844307858e0b7449742c785ae0b1c48f42d786060b5c488430386060c1c65e8cbb11d50c1e15988f886070b0448342dd858e0b2c48e42c785ae0b1c48742d785ae0b7465d8cb911d10b7615988f685af0b0448242cb858e243416582d7196e32d447242d7856623ca165c2c112010b1e16382cb197232dc47342cb856623d2163c903058320c447f42b3905a23c2144c009114a002a143c0091146002a141c0091142002a13fc009113e002a13cc009112e002a136c0091112002a135c00510ba001a134c00510b6001a133c00510b2001a128c00510ae001a127c00110aa000a11fc00110a6000a11ec00110a2000a11dc001109e000a11bc833105e212211ac831105a211a119c82f10662112118c82d1062210a117c823001508ae410800a844b195c00342178caa001a109c651000d083632780068417193400342098c96001a103c649000d07ce323800683d7191400341db8c5a000a0ecc6290005075e30f800a83ab14a400341d38a4a001a0e6c523000d072627e8002838f13e4001419589ee000a0c7c47b000d062623c800682ff11dc003417d88e2001a0bdc46f000d05e62358006827f11a4003413b8876000a090c433000504662188002822b10b400341138856001a07cc429000d03de213800681eb108c00340f3883e001a078c41d000d03be1fb800281d30fd400140e387e2000a06dc3ef0005035e00383ed0009035600383eb0009034e00383e90009033e00383e7000902ce00383e5000902be00383e30009027e00183dd0001026e00183d90001025600183d70001024e00183d5000102461e28008811f0ee4004408d85ba0022043c20900090206103800480fb076c000407b83b20002034c1d70001019e0e9800080c70734004405f81ea001202cc0f10009013e07780048097033c0004049812a0012023c0930009010e0488004807b023c0024027811a0012012c0590009007e0028027000d00760028025000d006e002801f000d0066002801d000d005e00080170005005600080150005004600080110005) (q (ReplayFast.packedGroup 6 0x23be41a844f0c0212c2476c10906d60cfa475c8390a3a11943ff85bc81ef044c07b877c87ff0ffc13248e981fe08c22a0c5410a7e08ca473c40104c91d4641a844b09aa11da3a3c07910690b3e41f839700de1eb20edc2cf0ea220fa0ecc1d903b61e121f1c35305c20f8a256c747050e180c25648e5969e2d8a470cb4f16d12036406885a91bf2ac456248dd950a2a6a435ca851541215e51b8a5090ab28dc5254853858e216452642c790a60b1c51c45c7888608f42ca84610b8d1b6636c886a8d671b644e286b310aa276a429c6d910ae214c4e348db90a20e5246cc85f10c5235e61d8c4c919b30f462548c79876312a462cc1f185d22ee60f8c2c914b2fb442448a3978a2f72450cbc717b5227e5e28bda91372e6c5d9489796de2e12446cb71170d222e4228b5a8e432b44390488995a61c8243fcaa7157921e65548abe90ef29f454840ad815a29b2437c0ad14d521ae4e288568db321ac36c899a90d7265c4d8486999361ada388cc9b19411b7e36f8a548e0f1b7c52940ad8dbe02b452b46d78dae28ea36fc8690e22108c20d87070dbe2812434c6d71481219636b8a3c8d6f327c35b45f7992217da1cacc810729218e63f839490c331ec399485198ae214242fcc5510a1213e629884e90932fec424484797f2211a42ecbf710ba1afc601485d8c46303a422cb1d1089210e58d884290772c6441d485b962a20ca390cae30e4120b6570882c90432b7c410480d95b6203242cc2c71469215e4ec86b2858f2154163841d081e27ec4eb83f4858f0b1c51448559386214e4cb89ac8d63249c35846bb924a1ac235bc8530d6e1aec65446b78d6e32c2429c43110a61aec65348538d6e32ba428c85118d616a463048518c5e31d2427c84f18d216a462f484f8c5e31ca424c8490d7e301a424c6231825211e42386bf1809211e3118c10908b211442383d51655211e3618b38908b1b045a34843908621141ea8b28908b1b0c59b48438d822d1241dc83b10860f5459348438d862cd241dc6c1168520ce419883b07aa2c9241dc6c3166520ce3608b408e4310b4417872115e120be3628afe905b10ac411872115dd208e3628afc904310a440e872115d920763628afa901b109c402872115d520163628af88daf1b5c210870713fe106236bc2c714591ace359841f08220fdc4fe46b3858e28aa358c3eb0d621acc1f383b907ca1b5a401cc630d6a31923f3c765106d1ab62b886ac8d5f15d43574661847a1aaa23fc23b08fd121e41a84870cc1158e12785628fc708f42e34453847e114a25ac23f09691f8641a84b3116211a23eec73111761ce23e9c19d10ee06822f0c76d0bc11f1e1c088408b8b171441c45c18b8220e22e1c5c3107116fe2df88388f5b0a3441f4631849e18c213fc27f0f591f0e141880c8cb309ac32c40b9817220d2258c4b1106912be25788348efb12cc41a46d58daa20fa0eec24f03b91b4e369883e885f09442174771847e0342147c28f107d0a46148883e8a6b09a429a40b7816e20d2280c23f0a01090e121883c8edf1f3c42047618f9621023aec7d510810df61be88408ea7133c41b443d847a10f2269c4d3106d1d1626488368e3315dc3d085548e0f0fec38c89dd13be0acc41b89bf138a26bc3838741932612744ca473d8442089c11847098e5e235439a457994b215e452d43d98ae20f62353c4510d4e15d411b47038e061c2442646d78dae24e21cac39519111cce1ca8c868d671acc4b246b18d6225d212acb7304aa2dd22e9caab0ba62ab2392cbc90de62f2a391c22904461cc2390cae707f22b922dec5bd10711ad61b6883c8c331bbc375884c817720d405d885f017115960f883910625127e41c84650a0d0fe641c8619106d0fa623284c8877714742b24399848e20f2165c2e906a60c4a132c23b07f1038e5b9826516e902b6165872105820b5c36f8a0706061ad41f480e301b60c1c1cc89e513ce0eec3918995132627544e9896112c602b424f88348e4725a44c08723132a27544b984bd106d1c8e4c7897b131a268c4db89bf13990fa61f4899d07e60acc4d946b587e60acc35a89b7139e038c4f34721858e28c2165ca4514861c841658a328e431b7c501841b08461c461638a2e8dbf102c3908711139e1b7c35a89b88e43278c38cc711137e2722388c6df136a26cc1dd87078db2266236fc6d907d2267a36cc3ed0db21b7c1af83670dae0b7236fc6b312cd1b6635889768daf20dc49b841712691b16579826d15e91b0e596826b165d1b0659d822916791afe5ff875d17f916a662c835718b50e562d48c85072a320a2d4c5a910811aee651828719491ade655828919591ad61f489a307e21ac4183897e87d30fbc35a86b307d11ad6358897a8d6725841a7883500ee258a358c9710c4e25ca357c4030ab11ab6289856a8b6f11242db447f88fe0ff41fc46ab888a10f2354c47d08fe08ca353c565039a15a21f1c36507c51a6e41b84cd0d361a9626b8236896f12dc41a46a386aa0bac189469f8d2a1a7c11b4229845220f234dc837099a05e426446978d9e20fa345c39105d20e12341c737117a1ce2340c14310c2051a1a3c34711220d02330c4450961160e2c185811099197e32d82328caf146411946558cb61cc22d4cc83190a16a43f0883e8ca3297c53a464f8dce22d4370464d8dae20fa325c7ab0c89) (ReplayFast.packedGroup 6 0x19b434b4a098f6a1eec38480e108a6280e4a5883693f320540eb49f3802e01f400a821c92bf1f9c00b801108e209d44af496f92de11ba4afc83f0e7e197439b8497106d02ee41e837504ea20fc033807d05960d4c18d895f0fbe1ed44f7807d00f60d4c00a8017043a14f41a486b506ea0de412780bb133f267c41b495f87c627bc03e807b06a6005400b821d0a7a00442388275049e280c50489f913e619863308489046603842294661907e1d0c33087f506921ad429e82670f8227c43c682090f3e08dc36dc413106d19864cd895f0cc2111436d4a0380fa01ec1a486b513de14f41ba837904ea20fc12780bb0bc228341a486b5140528364fc8a0b846626e441b4a09802e01f403d835306921ad44f78015043a280e29e8837082a0eec41c40bb906a06bc41c8027017612744f488370a9a27fe20a83ba93d320e441b875b0c2e27a24fcc24f13eb153441c49f38a3a20e24f8c34913ca1ad410485990ad527be03d807d13db23b441e499f802e0044241899e93b72dcc34f8b74914f0fe430684f88ea320d44ed88a70ea1231656b81bd15a91b7e46286df10fa293a36fc6df14cd21f652c8a5b10fa291a4f5cc3f12da3102274c44b08dd03e607c823689c7138c2748236839304ec0e4823293d320dc41c87f908ca26324f3c46501e523d6420843711e9279617a890c882f105c41b49e388d608dc31f86e693bf06bc050819c93b7276c41a43bb8c2e0eea4edc44b09aa12da4e8caab03022ab24e6c87915462a524e4c77d02fa12c24e2c84910892086410883a8e0f1c1c53348c58dbe29a2422c63b1189210e4218755108a2d724dec84316b126ee4218b56893b127441b41bd837a181c41a499f88e2267a4dcc44711e5250e10f826f1285158e3b5863f0ac518f629d863c92a702cc4a945d18ba220e223dc835057211ea23fc41508fd25b619c896c90af219442b48c9919220e24dac7f50eb9087610e89b186a60d024d3cbe9108d14362868914934b0c5418d80e106ae15424d1c8a511750a861508725107d267e21b883f0eb6266e3a18734817720d403880ba91832f4c391c95917ca217236cc73f0e45012602180490289009e01380470289197e41a8477114e12da2ccc5750db1165e2cc859704650a865e482a11795170e32e865e8b83170c46085c0931712242218589131500f60a0803d028d2646623884e91731ce445c872e931f15c4288856c931b20e407981d30311141e41c84630b3e141a4c5c4630879262624c8984930f2aec54a8a9e929f1cfc4a78655046526163ad87088bbf177c41b4983906a18044bd497f8a760ff4132497b906a1d24204877c88ff14ec23f495f88f2257a4b6c337046a1e744b649778e961cd24b9c63b185125be22582369187085441e45bd8c1e16f23a3c78f11861e2203bc0770e8d25b6128823692d319043184963846611e4320865b0c61258641a840908a9257e3fa87d691e7124c47946a589aa1a92027c141009e051230fc8410722187a4aec9bf0565256e1cb87ac928b20fc3ef8944920f200c48348a583b6229242ec1db10b921963588864901b1d54406483b8eaa20ea421c7551085222e3aa888a8e0f1ac438346d78d621b5a36fc6b10dbd0ace358840d056521de056887691b3200c46c48db9006236a427c803109d231635d88c491771aec45d484783b6211a424c1db17de21224acc6bb183518ee35d8c1c83eb18ec0fa883e92af20fc11986370d2d2556086810f0461254e41b80cf08261a6a040c0810469171641c87f70a3a17124a8c40d0d62214c2bc8650929f19744a6c73f0e61247612a8b6712332d245a948c98b7e23242de486f814206bc3e940ad8d6221bc48c8a470236253405649198e0e02b208dc11b14651aee60a82ef182d1ac64fb80e113f11036358840d0d751d5648c891d107d076e5f98bf103b61d5441a494d8dae1b7a47fc8ff107d239e1b2834a8c7b125c20a88e68c6718cc31e8630841308243c6494b8926125c1194949841a07ac37340f38ea603cc3a248af906a135c2028901115e1df24a3c4d909b62132480c9011069251641f863b089e1a5a3f1c45f0fc5250e0f3894084171a241058686928307ec0ee420984121e1249fc103127b0d541a0493b8ae214442b7491392261a3a49bc25b04690f5e2b8850907ae22ac2ac46d98ae208da359cc4718920cbc6188c3485671b6415986b292672d4c5b349318172009405b411b94b2046c52d492f88d6193c25c863f08b608da496c6f108b61b8a495cc25186924a65408a88924b0e4c1c2492382f604fc369492181be0c620e9c5c303a616f248fcba117512476587891b83ea2c420edcbf103b62fca48ccb0f0c762c4248bc6e702f61b7248ac5030a0117463fc8465093e074c2e145cb8b961742489c8ab0d19075e0eb822b1099030e4ea89d30186032411a45d18ba22132488cbc117ad1b6e36d86d2921f088c476490d86ca0d22485c5750aa5242661b8c46920f236442785f710c21c442f38868920b14dc29d823292072a2454f4189906e1194371851503121d4a07bc835080a1a2407b8113115e12da315c4070d1204542a9444d907e11bc235844d0c55240620284d7096d23fe23582370c721b5247ec10311f70d541a348f9906e135422d875291ef210409488f5872e0df2479c461087923c641a874f0812))) (q (ReplayFast.packedGroup 6 0x2d9c5a4825517dd2afe55f8868992b0acc42a4c939702299263fc39700ea051263dc8e118df2c045af88e498db034c057896e8ad3104c2b447e3813e024c3f14baf8252277a390c72110852226444888a95eb1c844454abf960e1c4244dcabf11352b5655f8bae94cb2afc5d649a58e0e2bd236fc6df15e920b6567882c9287299456a486d90da2692201c403106924a61a9892887ff19741ff450d8a6e1432172c2e51285302e4ea89d31816030a2dec83908ca16f2631c39306f9315e5eb8bb51781134e41b80cf09a5305e1fc8c16985f12242458232982f06b409481a296ff2a4c4354b4b81a62d2a464c8390ffe119430b851d11912c065bf8b0090db0c6c4368314981709ac2714c098f26251a5fecacd10592fce5318ad497df2df45804bb3825a04bc1184b9b95262a2a5c4ca9311b92e1e5aa8b6696e32df45808ba884b72dcc12d8b7496d32ef4460482195922082484c8c712e624242344b5d84aa2d225acc63712d1161e2c3858904652d2e057846b08b618a2597c63f165d1f8e2a687e28fc303643b844038806135c3f045018a2e140259ec3d9046e104c3534b2f8f3a1e1a590c63f0c9d2c7e2b885090ab1234e289879f11a519663ce86589623120c41b4b0f888a1f8a0c0caab03022ab2269c6a512a6104c45a84d290c321845814b0d8e862c2e24189518eb61cda483ca710e822542234c469120d226e5c5889a96132e2c31242b38e820aca549ca710ca129f65388876815b29c40568a7d15252c1e23485f6960711a42f34b0197162e4a57aca7114f52b565388a78957f2e2c5cb4aa781be0e4c18948a98e7a18d223bc0d90b4d11a664588011919060e23b88a908d106060c18181046929c6537812b14e129b642082710c3d29a64b98c3691d307c41654105820a23a2406c8df1019294e0f88391063507ce0f982170e8d248617483931241081e10382250e8d27b611489ec949b25743a0c741106d07ae0f582130e8d29164dd8b6a92430d544904a418bd62b0251ec2e911f918f632e863c94730d4c174834891a71e2c469878c91d720e430b88ea87ff122c1ff4a279042285e55a8ac890432314410480d918a2032416c8c51059222646288888e43231439049f589061d2439d4987814220d2494c3570812082a485c8410fbe1dba351c22306d619122d8cab9130e16be2e989288b4f0e940a040bb942e09d441f80bb0803111c03e837706f2110400b801108e21cfc1ba806700f6093c48285a70b620384282850906261a8c119844d06ae100448545a7907e111c48284410e7e24fc2d7851b0b4e20dc22989e88b5f20fc2238905089a0f5c2d78571120a178428982330a6a10043cf855506ae0c6a4f4c75b143902ee1ba8a1700ee0de405d81af0282038412789e90f8a093c00b801108e220dc4c2849713e927a625a8837129627a24f5cc3f18821e7c4f5493796e62dd40718936942f0dd40338a0f04ea005c0088471049e27bc05d8a171447206c510c989106d285e41f873f0392285c50fc7b50f8a1f0440788150da610ec37586ef0de2166441b875b11e62874229850d032a23fc209856f0ad6182c50f4a178392255c50b8836943f1e9c4264a1d929608cc32e8736915715642abc8ab0aad285e41f873f0eb6261424e894b142e286e06980af143624b250bc83f0e7e286441f873f142e114a50dc7b108dd28662b88a130b31285e281819511fe13e420983f90add255e41f873f0f761a5c369843b0de2166441b89850fba252c3358669038e15520e4c53b120a255c3e281c90baf261441b40bb849e01f40338017002211c413a837906ea02ec41a8a110bae22e645c8835142b1ed44cf48b991721f144cf48b9917224144abc8f3106d22e641f873f106a10ec27486d30dde1bac34b840912ae038438c835d0ab208bc33485ff08e6213440a88b892af20d4204883f0e7e0c4c1ab88370eb6120c479873712021974237864712ad284e06780d511fd175e204883f0e7e01dc222844f089624142eb8a0d8f621ed43ec87db0f761b24509845301c20c4c32b8357141a28542cc45d7907e113c03b84090e7e175c4cdc83f089e01dc204873f0dde1bb4274865701c20d7438c8559045e17fc25084730c3220544cd45d78c9a18e4274865701c20d7438c8559045e19a41ab81bd0bfe12844a6831b028a1cdc3de84730f36175a50ac5dd0dcd284e119848b129d175e3e185d71071195e189814106ae195a508c37500ce283e06f86a292df25bc41f44e98ae220fc2ba84e90b3128362b9857708e502ee4f980bb082e27bc03d807d06a60d2435a883913f30eec41b49f38a7a27ca05dc0bb12bf0dd4033807d06a619fc16546db88d6278c22e84b88cff016418d4657837a154a05dc01700fa005410e883d017609fe219806900f60e64124895f04fe1f9c35a89ef002e004423882750a7a1b6c32b83d9115a20da32bc83f0e7e1fd44f1846b0dc6248c09f87b50daa19b439c427f8fce1ad44f78375002e0044238827500ce01ec03e824f13e60cec29e8103107e1cfc165831b141209fc3e084790e121ce40908a0c84ff20fc39f87f50cae1ab441f873f0fea1bac37786f10dda11ac4f8896d0b32101c28c823304fe1cfc09087370ce203842aa427f8d2e19b433f86770e7209fc2a989f9085d195e37186d31246046432b89f0941b) (q (ReplayFast.packedGroup 6 0x1d3c2048ce5090e16f42b885ab07ba364c6644d959816085459083d91a31364e111827d04f633826c8c10511f527fe41f883d106a27fc170883707c6120c41c8b0f093e34fc6648d8d86ae352a4ffc835106e36343b587f5107e20e449dc617161e11e448289ff082a302c3bc893b08d6193a6c6c835106e20fc41c8b0f1b1a363e586874309061d4429dc2290c2e14743fa80930a76196c2e18c0b0a9a1434374c6e9046d363641b88391b0720fc3fa851d106a2c3c41e82230a76185c605875b0c7a172c36d854d1b1514ee29e89050c9607645ac4523881214ec29146598c7e07cc32c4d3398622f241508725123e360a24fc59d093d26465238d328e17308441f8b9f1aba2ea44518bbd134635d44d38d8514d2230446b8bc917960a846b9870b13222afa698ccb51a8e095448c482d9a6220b2699ca330af234ca6c5c50d0465148e29b85229b1309d413b89549b0f347468346e98eb61ba26c2cc211b09232646488369b0730845de8d75134e360c5348c2511ae23046b98bcb157e1c044c8cd7113d626426c2cc251b05358e44f89111346358a6c1cc211aee1acc4278d711b032afc46d8d7f91ae35e46bec32f186135ee6128d769af325cc4664d7792e630e26bacbc317b1228e5e088a290ff348443f49cd9a42273246ccc7711b1218663b88609ae731e446c4d7198f22182666cccd1081256e4ad883e99eb0b8467a4d5d9aba20f2448c129112135be58488a09adb359c5f74d158e7e34526b5c1f5062920366a2880c9a83350469545d5955a17545554d69803e00746a44d67815e02cc4ed4d658032006c6a440f181ea03c26b1c9a718f22422485c8410fea242a6b0cc6f1751357e1ab83469abb32b46964d5b96a6350a6accb9b16fd350e6938d42927b0ba449e4d57907e07c41c887ac9aab340c0ea4d2d992624746964d53981616f24adc07512b5330e661883e9aa30ab45ef4d4f890626126a6cb5511c12a9e1aa8aa68c1f20dc3ad84990c1e279a6a5c2231219352649b883c9a8f35046944d458af22e226a1cd2d1a832d7c5b34d3f881218f42914d3d8c2214e459e45238b86148c1194d1f8e922c2a4a1c0e1072223a243ecd1f17e6250c43e8cfc9a772dfc69cc8211a6134de1488931010134d65fe8d088e071c0c2cc4d3399fa2e22698ca95171134be20487490d11346e68d8bf3128621f464a472194fa1c82696cb8314c934ae5c18ad49a532e0c44d4cff937a33fa693c9bd16d92ade4dd8cfe905b2adc4164821956e2082692c87b1519348e36f8a8c9a431b7c0564907920e237268fca4d10ad347652688649a370acc42b4d0386ae161e35a834881f303e441a45418a822102280c5870a0113f629b84fc9a0334044204721939a340c3904d19969616f2436c40910d9017e02f86809a2f210421b88f69a2b1d6c3414d138aa603841ab83129a2311943ad86dc9a1f20d420489c88a2f1274246819a8a0308cc2828500893f20e430b8517093d343641b875b07d12c3e2cf8b0e99af08540848cd69a1703bc074845089fb145c27e45d58baa20e2684cb5f107a33fc44b8b5d1375341e5238d058af233ea681c5b117f90b3e41f8277059d34061c982e30f8d33fe4468b5f16d533f6526885499f7293c5f94cf5842a33d21f4c8370c2e0fa267cc8cb1081334e41b860f08ca334a67bc4650eb614520e9c8390c1e11940e945238e9e148a67ac35311cd335e1a9836b0695150623c88ca81f31d2420485f512f625844e4844301f2196c32a820b01ee17b466b40f98e9210242fa8ce70a82142428285530b8603e2679c8010ff21f1a678c0d5019e035c3ff85bc99df14f419f4501920a1402676c1090d4512be41a88f10c02113c45b84ae9817104c2ba84508b9711943ff85ca90df04a4437498d80ea302a4c3c8390a9a1fe44c6447b930e11ea675c2b712ed232e3fa8ce311961d82674c2ef11f9339e2a0855098c71ffc41c45bf98c621020c7c18f02f616fa672c48108961d3c26a84090bf212ea4d2c83709061d6c2ef487b934a296436f86d7146621ec52d4183830620d2071c0e3107931b606a8c6c8b83170441c4ce3936a21024a4c949046d33864aa833e99bf0d5c1a04cdb8a7a0d02605c129072e013a58fc601163d024e04d8093012a27a2590c6b51471274631e85e1046522be41a8749115d1a4636c883c8b971d6c27b439b8b961a441cd45b1951220e455285b0912321041c982e306f9090e41e824311220922346c75b0d191a4e4e88c0a8b97172c349839a8db3336c59086d919bb126441b44af906a1d3c20484ae99b720dc5908989121e22641b58109068533662e189f499af075411b4cd58e7e170c3ee4cd38eb6332a668c6a50cbd333e584889e999b2ecc47a4ccb81e60622590c81b10820ba45904cc98eb632ea590cb2111da331c12dc75b106d038e5f78ca504b6038c0c0880c998f08a439f868296432c84662c81b1081330e3ef844c96430ba448740f9841603e22c1c6ef0b0516f62358b21046d165e41c85970b79160e375846b080e160a660c357069132fe627884e8b07160c2a946e988ca11ac31f87ff0dd132f623287ff09ee08ca65dc73f0b861cda65cc0dd0d02017c18c4cb7807a08d265acb81113532ce51e883c8d1b119437140f181e21a32269c0b309a532b64de8b6a994b2d7c41e8b5518f6) (ReplayFast.packedGroup 6 0x184427c408f8a7a14e45d7406380c6023c048884a8bab346c5238579115d16de2ea86928877049423b413d90fe27342e98a811a45017e02c805e81e320fc15c895a81c703c407140879242021c55340f1907a20d458888f1182e20fc1cb843b01e2012e10a88370eb623a41748353125204f40878ceb0096355a21dc43b147a305a21dccb9182e20d430080f1042a14cc174835312520f8c631843b0307294c66d8949021e04344a1865911a61abc68b82370f6a1f142f084490b6e05fc38e81829973305c078821505de1f04476843b18db23dc617c27704ea25544d8471d906a30bc393871d0c82122c4b44c17908220d441b85c70eb62c7c4208815106a20dc24180f101f30f8c07c4b1f99f221b63b68cd88acb1714436862a80971594025843693172e1c4778b5d16e125fe3088c0b0e0634624a8c5390c22354a4a4c8c30b0d03de30b898f01ed22be64a89128baf12742eb45a5908206bc47b81290b49224630b88368b4b36240ce44fd893a254441b443b92920ff641f88350e8621043ef8c6d089e10ec42088350e86113c41b84830b8e0ff42cc88af0cbe13f42a085130a1216944078815112214d24a4c83f106a03c441b875b0906230c48586db06a60ba463189459642336c38189e292530ba44d8480d830220321fec8350e860ff2489cd591a7106066b48d650301122e48b894887fb122c1fe45178a2e20da485c83709aa33c2477cd4d1ac122be41a848319a121b61978c3112551c0e35688ad07b11b6e41a860108051a2e4d389c5118e170455f8a690b8a35c2315cc49197d17166238cbe8b83313c6b94563989e2362294ccb901c50ff61fe88348a2f10541f443fd87fa23ba18fc5730aee1c0a078c31f025203c218fc0e3063e20da27ec8410b8e11e448540f181c620f40788841106a1d241cd84fd0a03180420485490a2e20542948841106a18043a484090a9217842e182e10a0220da294c83701f320d43a4860108121524256863d08f203e228bc8410bc21b6c41b4501906a18043a484090a92343c457863d1a3e14a46c644fd81e20ffe420839b06460ffc407881519d220dc07cc7f5106a260c07c85630c8222443a343ff99d233e21cdc83516210c8e17088fc863f210441c858b11d503e641a87490c0210242a489d081ef15a423540f1907a038c07880f7199a22f418f881b0c3e09d413b82e91b2203e44aa8d5e863f23c441f40f781e2333440d80e314da20fc47880f1091a20d2078cccd1a02038c41a80f1107a0c7c3e280f6863f1804204850905d207ac0f9c53d163d07ae1a383570a4903de0818c17106d03c641a80f1199a038c41c8d010f8213f44c585c281e320f40718839196620d430082e9199a34043de87c10f8a1d244c580f70a7a043408785c109fa07ac2ba862b0a3607cc1ab80e107220c4c0fa80f107fe258a0f5c98b0e920ba43de87c1198608dc1c884370d1607ac3a489291a961d243008633063e0c8c280886d091625fc0fa8737082e244c3f38695048503de6808ccd102a203c071883510721d24204860105d21f141a38357125234bc1cd80f70a2e0fe42e240f7939203da0f9c835081218041748945072634ea0f5c1f303d6244a07bc0f7046d305e60b85d09a0320d465982e91aa229b430f827704ea2554588883d068e0d5c68088369aa320d40718d11907e2c444784d01906a1d240718cf58c02343c2048549115e024c29445c1907211742e785c0998720fc3a78cc2999b33340718ced895e20da666c835199a335e6a78836999b20dc0718c09906a30242e385e10db53026536883e8a9320d42218548948320e42cd88ea915320dc3ad88f891231a943cc8c090d49127e24f88388db71d6c66c40e3906a20dc41e80e3063b33b41b581090c8a0c72299c2e919ad038e0718835107a1b6c20487491aa2063e1d28841112204a413b82751a0225540c7431d8452347a0c7ccf505c218d41a388a904520d5c06c87e10d0e0c746b540e3906e3544688884105d220e45af851d0db6318c30b868d031e2a046c38a89152a2a7c475875b106a120c47b827504ee25545da8bdf107a347469185b11a3e1c241148cb31482313c666864b13221c845fe8b490a6620846848a45082634c45a9862d01c5354641a8d11106e19243a48839093e170c5854659840e07ac32c4d3b9a2622aa688c6db1a6620d441c87f70a3a20dc32486170b963442699c841025229b2688c49f19ee1a34119818f08fe16646854cf188b6177a071cb6701c627fa666c84105d20e9410a88e9136203640878ccc93ff30c46108d411146358c4d18d328db720f441a883f13fe21041c982e9106e33c41b28839112204a46798d93161a1d3c688822919de1e0c36d4cf1906e27fc42082e907262e7c41f8c21107a2a046c38a891a3a348c2d88a47186204a45da837d0af21c946318d9715821c845fe8c4f11fa28cc67e8d3b19fe2c246cc8b4916a6356c41c870b96be2d9c38584650a3a185c41a84090e9e313c3928bb51082088c6c9827d04f61ad44aa853319be104c36d853719e21d443168d631aa2148c22285b88e172f7c5a58d630e1635b43164cf1898e13dc35446db8a3a185c299841319e2263c59e86db098e1d426ccc83d107e27fc420883705d2318c10a835319b6365430b88389b2f0ba441a8539090218442fc8c0b11fa)))) (q (q (ReplayFast.packedGroup 6 0xf462648836839b0f440e6854e8abf20dc2b0855f099116de2d185a1046516c623c87ca8b2f20dc01a883500f200ec016802b0e92115429785818c0e067408e44c9899222dc26544319922321c218453198b21e9462d452d8f4a0ba41a0420184920efc32182008a571fbc3f9884c868b1e941a2889d0681145e42081230a2d083610682368a43089411b43458f4a0d1228bc393070110c664c8c8f1942325c6548c9f1962329c6578430877f20f4124888f04890a0e14183be868b0b841a2405986260c6c02c832b0469141e2be858108d513fe08e81a489f717f4301884c89cf1fd4420416982da21cc0b444e584e609bc11844a986da0d221e2c3c516090c1e183898081b7036c4b5420190620802075c83101d501fe418807e80a320c4028449f89ca139c426447b80da0192005c829001511d6413800a88db207c00544399016002a21ac80900151096403800a87f31d9c00540078ca6001a1efc531000d0f6e296800687a714ac00343d18a42001a001c4ff00050f3e27d8002879b11d400343c988da001a1e3c43900050ef621a800285b71094003400180060f7c00042d980060f6c000400980120f4c00542cf80120f44005428f80120f3c005420f80120f340054205879200220e8c3c70011073e1de800883970b6c004413d85b20022002c20f000903c6102800481770744000408d839e0022045c1cb00110226045800480c70224002406180c2000202ec05d0009016e02d800480af015c002403180620002017c02f000100b60168000805700ac000402980520002011c0050046001a010c0050042001a009c0010026000a007c001001e000a006c001001a000a02fc839011a018c02f408d91d620da02fc05f0a2e2102031c08d00bf20f402f82e906a608541a4883d06ca30c407888c91502017c41e80bb0a66291c692835305d2085466d8b2118c62b045af828f107e1c945da8b9f18422f7c51e8a330dae341c2d8850717fa333c41c80630a3a0a3c071c83f187e2cbc071883680c7018c4888d5d095203de4e08cf701c7185c24f40bb90720a3c41f883d0db2017c043c2150ffe20dc590852880bf0a3c41f860f01c61cfc02f812905d2021c6598a330dae291c683805f051e20fc0788bdf184202ec5cf8b490e4a2b044648a81196628cc36b8d230b622ff454a813d15ea2adc2e889a31ab617544d382cf010215e441e8b5f07f233f2043c7d313da156a02fc28f107e03dc1478b9f01762d24078883f16be24cc5ef883d0db2308468e88c91502348c4e68d870b6222242bc8a4703a635644168ab70e4a17444d18d5b0baa269c167808116e23594174860f0726038c06f8087124204a402f40f781ee20da0e9ccfd196628ca05dc83703a626ac23d8cb301e20ba4147883f19ca17e42048393161a1a4411481290176200429c89511aaa14a223dc0f1106e074c4d5828f107e23245408ac105d22c3465989ed137e12a20e9ccb3106e0a3c41f80f7152a23245408a3310fa240c0718ac1137e11ea07bc0f105d220e41c9812919e61d6c23289891a2a1b8c34888131032178c2f685eb045203dc0e98d030b0514a629c897e851f038c03a82e90b2e16dc0948529013a0a3a2cbc12905d2038c46480750c1e11dc147823b072602ec4008839106e14742e585968c1f06bc07142cf984235ec6bf8565059d0fe6540891307f117563928c568ba3356c6b7405f80be32da294c1af0a51127e5a58b3c859f127c167856280c7018c34545b780c616922adc0a109f914a6464843a827b04f441c45078b621c8469a44a99466175224fcabf10c2018c6b842cf80c61702147c06311e902ee03187c6811b16744204081976a1c945b4406381e220e43fc8063093a175c41b8d0d0f8a22443ad85d108260622031c0e31072229c031851d0a0d018e16780e309f20e4c0d7812911920ba4254834d06a2020405d838500c6020412780f10e7e127c41b4063872620fc03a8c7f03ce0a3c031808d12b5127e24f89e881030b3c09480e3035e0674464839312aa01ac027808089532324094839305d214a4040c837059e04a407181af033a04340878839114e03c41c988c908ca127c31e875b0b8608cc68f824f12aa01ac04087c50ab502062e18cd50e7220fc3a5843701010b3e41c87f90b3620dc24c84a8810302041674517907220dc30b875b08ca172c4a58517130d12a641c883703a6334a1fcc93315020fe207bc68d19ee0c7c07b447b9042289c2db890681030a44498804901010fe65b8880d131503c607188c9025206bc05084a907f2011e41f8271072e0ae463f8075131a11ec07880471a6d0fe630783f9106e318c68c43f9906e1d6c17480e302520fe441b864901ae034c174883d106e1b6469e8129106e1ad46c985bf148119265d7886f021a043c29e8471115e16fc20a8839093e192465e48af8ae21142307c0e3115e20e4307886e915f038c047883718160fe607180a107f220da254c4a901c6028441b83f910ff134c2408baf10de14f460544a981c6028441b871d07f2023c254827104f609f441f8955175e120441e822318c612ae3258703115216f2254c83d1072088c2548103127912a6071871d044620dc23284ab05d2028409489251002023c1fc84830eb6269466584a91aaa263a255c4ab13491c761748693921e20f21fcc3f90cb3) (q (ReplayFast.packedGroup 6 0x20d43a4802d0a4214bc128823b03fe1e941a082ef0fea1e3c16083cd027e0812160c2370a56089445a820483ff00bc010805d005200d401d802b106e20d401c8749005a1484297825103fd016e3af805a848f2aac0bb8aac842718e411b41ff841a1fd410288b5027e07fc37342058fea1b84321824884071fd403cc6410c9d008601b8039006a20d401d8251005a00bc015823b0042210429683730a4a080c0ea85090a1614e4268839302520ba41c088370b7201e40a18150840720f441b8765108207440ad41ff8bba08da0e8c2f506ca0cfa0adc8410a5a20d43a485b9041a0dcc29281cb02b6083425c813f0a4d056e119815b046e04fc25c41cb88c212e20adc519079e192c0ad417d877a071c119413d85d2145a06dc65b0e6d021619a884a804b0dc441a4021842600ac0ff88370eca20f40168035106a00dc290803b005e08ec01087a30f4a14b41a2834106860bbc0e8836d06c61fd404280d301ae15c4289878d0f0a1e641ed86410ab214dc119847d0232110c22283bd097220fc3e784d1023a0e943f481bf038a06743f584cf03620f8426d870f0e1a072c0124085805a008441e802f0f4a0d0c1a2836d042620dc3b28251047614ac11b813f0c91016e30d861c804b0a7c42540218c5e188c5da8035106a084c03c802b0052009404281ff106e1d945ff8ac116be20f401680370a422b5c02d8a59146628944e983f30606264c49a82dd06ce0d7c06d830707e226844d489b7069e259c4be83ef133a26cc4e789e10816281c16b82c11462290c01d892707ca24e41dc83e712ca25e41f68999135e272c4ee83fb140a106c2118a2f147e295c535897112ea0fac4cb89ad138e27641fb8a01083210845168a3b14aa299c53f8c9b007214c45a4805d16e60084596802f167608ec292817d0a9e073428483d30a1631046108a81155a27dc62786350406134408e8a9113fa30c410281c1037e0714537819d08220f543fa8cab137e291c5798ae714f606c420f8c8d1386293c5468ca31456275c5318aa9146e0fd453c8abd149627ec5448a5f081e2a9453a841d15722a145148aa1146a2ad45248a5d14e62a0c54e8ab10c8a0db4632878d048e0bbc23c82d3027a072c60a844517be2fc45e4883f174210c41d2891b0515091e03c883d0ece1e343218479048e11141b1883f10960e9422a417d807600ac0168035106a148410988370eca00e4128874909060834259817d046e1774251c7f50dcd11560ba814286e312fc26184b2842700ac41b802d006a20d4290803b0df907fe41e802b005a00d441a80370a4200a401d803900ba0944017823b0a72115441b87650c22128c16a81ff0ae207543d283dd068507fe30888350902160441e823703fe1e941a2834306da14aa0ffc611106a12042c082370a7220f429085530e9207fc2ee82130abe157408c858d06e2176a0ffc8350a4214e42a985770ae6184411b8749094e08342ee84db0dca046424081ff0a8e1b9a22ac035007611522c6c7f508f21e222c0c13f02fa133a2a3c287102220943d785f08a571fd431f85150dce118422484790f1d07fe295883d0a8e160442686f90dce07fc3034581902e20aa2a3c52b08f21f4c31f87f3109914862fc858089471d242c6446791060672224c17b0a410216313808486e717e42a342178f9e233c3ea420399060ea46424201912a0e02090c54f039a1e2a042c12100ba00bc014802100320044006807f040202141b9820282b71774109878a824320dc3b28837005a00ac10b8449005e00b43d28343068a1eac296834105de1e8c3d08035106a20dc233815b094600ec11d883d06d61c842b885130ada14dc41a84670fde21043fa878d09ee1e641198121077a12cc3e584d909b62054426472184a220dc233815b089200bc016852d10821922329c4830965187640a882a8b2f0b8c329444982b620dc2cb8037006a00e401d802d0056094411d88350892187410bc611042d187623384a30fde14940ea85030a12142c29c84d1023a053c0a183a5107e111411986370cb61a1a224c83508ce128c10684490dc9085e30e84d08427084c10b8684889320d423384a30bba08dc0be8449089620fc25384d10c3a1fbc29280e1023a053c1d2814289a3067c440819a894f20d42fc84810965128e25184a70e4213423f9c7970f1d1fbe25084a5099d1f4e40b87f10c2a20aa3b3c78711c61e2a106c3cd04191c8625184a7099d0836106823682b720dc01a8835007600b4015872108aa056c01a87491069056e0ad852e8c0f20f41b2824682b7181c0ce815a8e4320d422a819f0c0e1bf63a4852e8a9f0f7c1ed854e841b083400386848ca721041d885168c931fd425c8515079a08da2c6c48d10361cd2218c58d15a22b345718ae115e22bbc57f8afd085a10ac58e8b1b16562ca459c8b37168e2b245a28b5b15be2d5c5628b6f15da2dac56d8b8515f62e045758429173a2be458c8bb1084e2c9c5e28b15166a2f6c5928b4317da2ccc5a98bfb16822d9c6038b4f16fa304c5b18b99183e2de45d68c2d172a2f0461d8ba917ae312c5de8be918aa2f4c5fc8c6117ca30146358bf7182231d46018c1d181e30a460d8c37184a311c61a8c531886317c6288c6918ba31cc6338c8118e2322463e8430841b0f34106460f8ae615b22b0c5730aee2132264c6fd1099) (ReplayFast.packedGroup 6 0x151e09a85468d8b04a4179c1af02890bc617882f304611b0e052823a8d83097c131884a8d7f018c04481448833007401180c3106a173c41b426396e6098c5ba425f96ea2dcc12f883c84c7098c41e41158832076a080c49d132a257207ec0fd020208c2063c1150182031c0ad46bb8f821f7235bca9f15691636204858c8d130e9403a814a807305c401c43c9991a0ecc645420b86a20f2207ac689041603d411b41ff8346219c0cd4085987e31040ff80848d571954398865d0b6d107603a807708391a3e13c884a8c5f03640a04623837205021a5c34d069500160028234899f18442674621838a1d4a17ec35305f916c642087f70b6115ce1c982ca87cf0e4c2a3439d907e15cc1ce439590060e520edc6bb03b60f9a1f5c80307d50f163aa83c4858f103435882c687ab10343aa86b107aa2ee2072c40d0d621d5407243f78d6210341fb43ef8d6210341f74307881a1ac43aa8307171d0fd620686b107e90fc6358840d07e10f06358840d07810fb6358840d07da2a8222ac80308a9039e07387708c3b124c3974315846a056c0f783148c0f091c55c4603873a2344369410b86d6042c19f45db907e01d41d2828a8b9f275426e89d28b5304240e081a282f31bc40bc86e28b1b18042a8458180e205cc0a443cd874a0f320d2c1c1034915ee5af883d17022e0c48e404d8926117c21e40338206239a010c04d004200ca161c2c3059a212a2bbc74b05721f72132c497082a0992003c83f000d15ce458864c88b320dc26a84590ea5159e41a8601081214ba1e8c83708ca0f422afc5710a26159a270c3870709137e27084df109915763fa892e8a8f0ec41c24531829e05121e4c34d10950d7e0e0853082ff0f240bf835e8a8b119436e43cd80ea0f322a1c71110d10f3606f8140865319341e68696824f04940938230864f29642bd8a5a822b0ca419340078c721a3c003864c81eb045407a856e8a6304240cd41fd83fa0772295c8bf0aa5149e1468234864f0c9c42545178b9e08da285c44708790d2e1b1834a89ff06ac0df81a0899b17e426644b3846612cc13244cf8bea133629c85f089971ad41a143a787220e9a065c0cd0196212a259c5450a8608ca253c1c1034d0e9e1d38366866b0bac19a447d83c60772096c841072604b41be447b80ea1eb220fc491087907a60f381e9083b20fc39f86968837308c61943e798322fd41f34419979e2f82208cba5177d103e5d28bb888172de45c740e581ca2d8a1e2c3c510b50fee5588aca87ef0fb454d43c1878229d2163c2c714a10fd61638a4a87e70fcc20f8be287e70fcc20e8bd087e70f5420d8bba87ab0f5420c8ba687ab0c1c2088b90860f0c1c2078b7a860f03942058b6481cb0f540728833060e2c5a1eac3d516a103961f880e507f62b721f8c3f107ee2b1a1f8c3ef07ea2aca1f7c3ed07e62a721f6c3ed07e22a1a1f6c3c107de29da1e0c85307da29821dbc23d002610dc23d42878c060a1c3a687a30fca2092076c3b701d9020e1db808280a70f04029439590be0e5222ac85110c510c661e8c4c885b2f1c5ee43e595a20f92215cad307c910a65548abc884f327435b4423993a3282210cc7d0e650fae62883ea883f2f3420ecbb708372e8c20ccb8d08232ddc207cb6108172d341eac3070816103c58983d51645103e3618b3088171b0459f43e595c60f921f0cae107c1041e56f8106878b2b6c072430787f60f142058ad9060e2ba2205c6c515ed0fee56183f7955e0fd654c83f395060fc653983ef94ba0fb6524885887d70fac63385a918b90fae3178c7087cf0f9c35f8c0087cf188c60643e5885a20bc1838af087c310ac411830715dd041e214881d060e2bb2072c427100a0c1c57540d1847e041c07280d0879f06b406f81468797040c16d4065847a01ac0324289847a11f4355405b8512016a1e1c1af09fd0aee15d828706b20f0a04bc267012d0dee1bd884087070e0c42043bf84da18821dcc28707850e76368883e81d7147c075407f8c4e01fa1c0c2790ed10a2e145883e85270a4c41f42df84f20b7a11dc23d00c900ce11d8032842309ac1084373850e2092125c24b10790906120883c86e30a24415436d8fa221021b3c7cd10810d7e2658836869f133441b402b979200ac5e54345906a1024253433585da08c2199c28907950926052812704910cae0a288710291092611e827304910c1e57381c515c90c0e55c8abb15562ab454f8301910e2a5a17fc47107090bf60f883a506250b7608181ad03450b6e0d9819c85af040c0ce42c181c21a02089c2db02261a12146c29d0de620fa124c06f00c909161338234840b079c14641ff987e0ccc62041cd907e0ef43db86ce82cb0e740ba814482b70cac19682348243026404e823080bb0bfc17e8230807720f412587e6807305cc11a403785de0d0201ac37906ee0592017c56d005b22b42b5402b8e021bec11b40298f221e5c4264021806e00e401a883500ba00ec128802d005e00a4015823b004220dc0ff88410a5a0dcc41e8249077e09143d5864302b607342a781210f0e0c041c981290409056e3ad815a840b0e041d941ff805600a4010802f006a20d401b802d00760174290883d04920efc12287ab0c8607fc28987670a9e1e941a082ef0fea1e120ffc02f004201740148249077e190c41e82450f5600d401d802b106e))) (q (ReplayFast.packedGroup 6 0xcb418c40a995720c0c2d7407d86b6040c1a0407b8b52219c1af4069848e2ad2033c38f077100d60338275107e10041ba806700ee0de40548167035e05040708b5f107a00d45a489ef06ee005c008847104ea20fc034807b00fa093c2bc80af042223143e2824f00fa01ec0348017002211c413a883f06f20dd41bb89ef006a02a40338167015e30c45a48ac114de2a0443b8a470af21c1c53d8a8d06020f944458077035e013c5af883d189e2e2c1e48725176a2e7c5ef8837149a261424b849d0a9a1d541e58a97126e28cc353824715462a7c44b885506062ad43128651159a2b2444f88dd07c2041c46f89bb16a60f145b58b6711ca2e045be840b172e2e4c2078bad175204545e08bbd17ae2f4c4d38723138a10346138c37186a10c40b54211896a23143fa8ac114de2a0443b8a470e0e29ec546830107ca222c03b81af009e0bcc41f873f189e2e2c1e48725176a2e7c5ef8837149a1d6c4328a1d09e6293c230824702ee24dc531889714f21894544889f154a0c0c56683e113762dac5c08b97175a2f045eb89a7138a072454b82110ca2215449f8a3284232314618886b156a2b240838b5316ce2df45c98ba9177a2f4c391840d186e10c446e88df078a2394205840f022a309c61a816a8393185c28e85c882d7312442788db0bee150c2f3842107d6044e6228c21083502be03b81af02820bcc41e89e5015e1f14185816b106e261424e84f9029902be1ab80e1015e07243de830b02d6147c39f88370eb6252c4968a1d08c2072c0bb85150bbe1b74363859902261ddc29a892e839320dc0cac94b1309059e00b801108e2288a057c0e1096902ae4f2887503a1019e1ba8067141e09d400b801108e2093c4f780a9144620fc39f81c9143e07244ab8837107e1cfc3ad8985093a252c50d883f0e7e286441f873f08a6140c0ca88ff09f2104c0e2856e8153093c03e8067002e0044238827506f20dd401a8835142222e4204883f0e7e01dc222844f08962414506883f089e01dc204873f1336193431c84e90cae03841ae87190ab208bc3348357037a17fc250894d0636051439b87bd08e61e6c3e18176811307143a240538be617ec4264035806a20d450a807d00f627bc41e835304fe019c2b98089082e0d2435a86ad06ea005400b8275002211c401a883506f2014c40d899e80a702ac12880af093a014402980a881571fd441f87430512096a029c053015503b640d8591099d00d60448417107a27bc03d807d006a0d4c1a4827f0d6a1ab201ac83d00fa1d4c1ba8017002211c4033824f13e600d41658a0904b500d64f98089082e27bc03d807d06a60d2435a89f904ea005c008847113e6019c41f873f06ea0b2c0708211006a1f04075c7dd106d00d612782750112105c4f9807b00ce0d4c41e807d13de20fc39f837506f227940768035107e1cfc075403586361fd41bb89f10a3e059c0b9896d0e8e18fc2cc8034842320fc338866d0ce619342aa857508d503b63fa883f0a321db44f880eb8de2248c3148836806b27bc4f98089082e11440e286af12be1fd441e8375002e004413a883f00ce01a400a84f3106e10cc3ad892f04a2014411a805501da020c03f80350a3e03ac2b5878306421b9c37982108d5f27cc044883d13de0ddc1ba837904ea019c03d807d049e0d4c2f0883f08821fd420b83490d5e1ad439f844d059615d409c856b0a3e059a357c51d082e20fc1a4827f0d6a15ac39f857508990226044895e8d4f1b5c5278a6314f22a2c3288cfc82d70d94192416782d6059c0e288370c4e1d6c4a580f3125d19860b8814684ff14f41a34089802e01f400a821d107a022413f40af819e02bc35381c50596038435781bd03410a2641f846f0896278a044c83d06ea09d441f806700fa0b2c1a9831b01121f7c3da83750e6502261f189ef00fa01ec1a98015002e087429e8375002211c413a883f049e02243b2875505121982044c07d00f627bc1ba8275107e093c3a585e10ece0d2435a80888ecf1d54505476584ea20fc00b807d00f60d4c1a486b513de005410e80898a7a20dc3fa826706ee0de43ad841507761ab44f180cf0aea1a9c2b581c50a3e05ac04480348eab0dd412787c50b261cca3a9c35b02060d1a144c519046620dc23089b905121d2e27988348e6b15c42aa473389e620d44cf473190362622397c17502de212a2c9c5930b2a08ca279c17300e21b12277c4ef09e618b22b9c0df0ae51c8635a83650f19125615782bf056a212a09ec13d108112462488495046501ce11a803900e6012601380490d7e025a233c0a10366067e233819e8e231ff41b846318c6e18c2253c11d094d1c3e391870d8e4a2f4a37ac1af02420672264c6f5099110a603a814085ef0bdc17c86ce860310a443c8aab155a2a8c18046fd8e7e1cea37dc1af0252069a0d2c10903491a765b98b750d391ac645288448c77212445d4107820e20ea206c63b18550fce37d8bcf17cd076e0ed8755081a1ac41f946fb90ba256237ccbeb108d1b3e05286ce890b121441b449b893620da355c8cf0d551b8e0d780a10212129a23dc83f074a11ea2c7c58f088e107a1dbc00d076d180e301883e8dc31d0c24187348da7102429283570da30cd41a3459b80ba0772247c48d0c1a166c26640a38e6e1a0c0cf848f014620d20d4c1b10352212a367c0a70461) (q (ReplayFast.packedGroup 6 0x8fc23b80d90c8a0d2c2e1814306d204640e787d1035100b60168b3c857f33041258647057d1f4e0fe84a28fa30a6431447cf8452337a227c0a7014a0cd2102c0a1106a01dc221844f0cb6197415682a5046608fc367883f0bc221041c88204877b000c1de47cd906a24c431147ab837a17e40d0452797960a8429340c7907e07c423d40c583c61eb205fc0c7018a02fc0ad458d8a0a16323bec2e104461eaa37bc835081218143be459b8b3608c234cca47146615e434c44298e7a07421efc1af072e04a421443db87be0f6c1ae459f8dee1bfc426404d8b3e0132120c83d06ca07ec12047cb8e4a2e823e1c3ed020d1ede03b807512c11e165ea87228bf727242cc425784ae1cba2e9c077009d156635a83650a321e12054ca8908622a9405443ed949a21945278bf315160fb42e9806882f714e41eb413f827e05ec30144e989d230fa2abc06b0bf5121e41a874f090d115e22b843c80a7158429c855900a6155a2acc5390ac21562303ca651142181a3d7c00d086e01bc11d416790821fd40b343d595022a5c12383d481cb2a0454b824701c901a65268865149e2fcc42a8a9300d22a041f7c3ef07f7091c1fd47ab86aa00ca372c7e711f119fe222822e8c470db402444cd8c2213321d0c35103760e822fdc0df0c450c4e33f8312864b0b541d7833283f307e419245158a2a129a15dc3a30575097601c825d0e5d0dce2fd83728bbb177437243ad8aea1552141c3ad050515660298558809300e402482348d030c3c186868081a3047c068415d82ba0564340474d8c4e13da1b9c74d06e51e9624c875b0b861bf23cbc15706550dce40887db06e506de425872f036e05123bbc44d08d61dda35bc57f0c310d6e0978064809301c402440fb81f60d6a1ccc64307310d6654486b7020d019e1ac80668ed3215c3b1c57917e51cce23c896886db05c41b6450f8a1e2452357c763187d0db606e868086cf0db447183668b9b2ad41794405906a101426b877c84db194413686c084cf24dc13389da884f0e4c094837c873b0e744b74423907a2d7c12a86ae843f087c3b4439d8c720e7210dc973184a30dc61a86b30e6501f610d807c87430e842e643bb8846109a077c0e901de0eea3cacbd30df1119e08184668ebf2f5437c47078e0e276a388c8190ebe1c4232bc65b0b6d0afe34f868481630afc05886568f232ed420740cb93aa032c4e9460797861044303478f969231ea3c6c4110e1d01a65408a8910d601a23c4cbc317ad1e1e54083ef07ca091a1afc73f06be1dde45986d48ed309ec4a0416b802a00340b546318cb618c2165c2cb10850a2614488428ecf0b2c44547658512222a211cb0708450bce56782f28e971d2c420438b871621021c7c38f10811d0606b8a1281db126407646e3823a1b8a183c741060d0bc6178874a8c0f2f5c5e986068a1704bc035814089d313a462041f783ee0772231c4630a1517de2fb8c3e8ec71e5462043718ff60dc23abcab507f5174e2e983c48eab2ed45de474b872210dc1c1474587260bc41be44f38c3613ca3a0c3f7048e237a399cc43099f213c1f584ce8e2711842ef45d38ba62ad2271c9d513a6138c061470784d224da2e9c5d3152d1b863708306848b30fc620862d06720cdc12240fd81fa067218dc33706351b9e2068c368dc32e2446f46c78f3e25b216dc12105b51abe5b38bee819b275406689d2818b031406346a7959a0bca32bc72f0289111e223865689c709a4271469d90821fdc2a687608d33215454946698e7e1f7232bc589009917de2fb8c40879f04741e7465196e62dd434e8699109910862108b02820f2b24083462595262a2c54f4051882e0142309c2f112490d861c980df06c20bc418943f187e20c1a303c63b0df224222fbc337067208d22f3c45b0971019e0dd82d100cd163e230858e8817039413f840b16b9173615f83b887170eac1c587c68b5f2394205457b908209c41c7408b8336022c0ce43718c260dc22b9c7ed0eb90ef61de82328a8706fc0d3451788c21b72267c8db0842133a279c76306e113b63b8814d028d13ae3ad873a89c30eac27044e98f2a1e6c42644cf960e2c0c2a1438790820e1c1d587c689531d6c37041db97161d0453881da88172e2c20542c78e820b1a1eacb8b0e8229c446283d481cb1d0453880e487ef1d0453883f687df1d0453883ee87eb1d041fa43f18e8229c41f843c18e8229c41e043ed94e21d041f6438390820e0c442837c894f173428b427f94e22e2c3a08b5f04fd0fee1fd81068943037c2d34473954a0c0a1d3c39110820ea41d388e306d910c654b8aa30c0d10ae420839104e20df218bc31b10e20c5a20dc03906550c6661a8bd306311006389864c87c30b241f043e591be0c1a014c2070c7e1d1c373875700510f86020823886830cd44aa8340844b18fc3a382250c9d0f264ea89d309da13ac42640d181b203421e2ca8b153e01a21c7c39105d2187c442838286f30d5c254437781ba050a1bac33506910d7e41f873f0c990d6e1ad8342865b04242534059846a07bc02c4321820e285a18cc7231849010e3d680430525041e462810683b723140ed4307918a0f12179c8c507c10b2e462842a851323141f240e5918a039213fc8c5060d08be41a874f081212c2108cb6d0af505ae06f81ad024e01bc0a041679082206c3b040af81ba) (ReplayFast.packedGroup 6 0x20d44b084090e9216cc221855119ce17b432a42a9888623ca146c19919be06c441f819703160e943db814108ee0a2e1458835013a23d4511428b8bf2102412141b1836220da0f0c1e103ed06c6146828b0332065c24d818b036108be28386b6836320d42fc852d081206c411780770726090c0a0428d906e210440d828b093620d43a1875b095200b439d428b8332065c0c8818b014220dc32286b5107a1b64308853907b2302c39f8b4b0b7a1cc44c4875b08d62cf4400821d014618e404483a9080109a635a803681cf0364073424b83de0c6a121c0e101be1492120c1c306d20c9210ec84110020872116c73d067d087e42083af1082087609a87c6836b06d41dc42178056094403142138ee630c2108c1ef051a0a2a100c79117a9061e0958591030d07a627784e88373200409e410b844e042a0d8c835090223c20c9c2f9067d04fe41f864d027e084a0c3c1b90799061608e81af0b0105a611984150965014648b805081630ad405841479106061209bc83f0e9e0e72097c777107d045e09183e682230f041f6410787821f0a04fc09f0e65040609787ae81e3088c66340e989021332072c6150e2103463d4837081570bec09b80e681132104100837a8107085c420407f8f460dca034c2ed01a1018e2938bc880af147c08b856a80ab0d7c41f403d887e115a01bc33f10ea0d22016c2ad0e2a127401680a1014e029441a865f106e01a401b803d107a197402a805d121e005c12784d50e3608a402b87290e361c540fa81e70d2e1b543dd87b10f72081c352850d0439015e2cd86430fea1b74230847900a10156094874480a31b741128461098212fc1bc403d806e01a40508835106e1c54016849d0cbe13541548229014a029c02e8837014220d441e824106ca087c0fd81d113ca02ac0fa824b0a7a061c0c98357045a015c078856708121a1434a869f0b3209a41ae823501c20c3401e403780d2028441a88370e2a00b424e865f09aa029405382ad055208a442080890222039417b833f031a061c0c980510fc600da028c83d048225040fd824b00ae03c4028856700aa020c01c816900fe018c1954037845220f44a081fb006d03960508835106e2104034824f005a1ca438d80e50fc6185c05d80e907a103960508835106e1c54016849d0cbe135c26a862d1862040443286df135226fc2e782c702221d8c5478579148e0fd45498a8b154a0c0c0568301011231dc0348c4f04522a5c1e282f3059630841758645127e0d240cc8a3306a62b041838b4916be041c5aa8409137623845b58211111a091c44d8bb501c902ee05d8840825b06c415d4111811208a40848644817715342d8408981120dac41e4089814201a4016849d055a0aa435a8841049e20dc41a87150cbe136c26a871b04520bac09683a9107a0d8c1b4865d0ace102425881bd0c0a07a40fa81e10176079c36a883f0112105c45682430222336c1a8830f023a09740a341118dda2cf2044c83706ce0444482811d011223ca1b3c4d509ae1ab447f412d825a20f2072ca97106a173c4d4854b09622b043008a8101ca09fc5808bab15aa2f0c5de842d17b218ec4638469188e30dc4b982918df22f4c5ea87251742103a0f4c24f03fa1f4c21287f500b61b742b08461098212fc4828450825b1ca4420836705d61c6c114865d03d207f43fa875d0dba0f1c23c40698202219405089a9137e20d441b85cf058e1b7c0568715005a127432f84d509ae02940538c4f0e521c6c15682290d9e255411f82910752308417686450c5a0d041028353127e291c34c8b49146620f45af85790ec62a2c4b0856719b20d945478aa506062b04540806918620c043b386a70f0e0e4c1d2812d137a2d4c6528c77107e2e7c301804d16d608445d48247152e223413f889b0c0e1bcc5e440898b6e0f1c04481a285230294148812b0d9e25540508835106e1c54016849d05da25842b38409096203640de818503450de6482859908a10afe3d387a9128d0a46367823f106e00b405088350e521c6c10ec8f319b108261a98340840b1a8c41e40c5818a20fa07dc8650ed21d8c5198a4f148e0dac07d4185830a063427641cf8ffe15120bec70d0df10466134802a806f07d441e822906ca0cfc1a4824b020608b420482bf0b8500b6227820500ee1ca415682a5006e04640e78729006e046405280a7055a08243a28209014220d422584450e5200dc08c844f107a20dc05280a7055a08a41c98613127e0ecc487865d0cb6170c23c89050a321f5c0be8547044a16641ae83790059073e41f83a50f5a073c49282098e5200dc42083670cba196c1de89b4823304ac0948367108100de2278205107a20dc0508835014a029c394871b055a0a941d48119006e111408e83a906fa21b201bc0770e3608a441f82910f5a23dc3b681e712aa00dc09385c30c8a0d2c1a8830f06d2050c39782990395073e05281e70d9e255406c87e10286055208cc2ad0752113c1028729023a0df40508835106e20f405280770e361c5415482290232111422586cb0d92243c49f865b08123364482823f0a321b3c0e7823f045224fc1f183530ce208740f283490c8e061c0fe83170d6a0cac3c5817312d9073e3e980bb057e1ad41b287f5041216640164119854a01dc1d482ad0f5a0a4441f8205023a113c41e8837014a08a40f386cf12aa))))) (q (q (q (ReplayFast.packedGroup 6 0x11144794193821a064a2d6c10d01cd167e4d38c211142230431d85808b371e142c0413788d604da265cc21176a1c9444f8911177a268c4d388c10995164628182328b1b07143d5427f8b9e09fa22acc2708a9162629385ae8b070fcc495455f8abe1a6a16bc1ad05ad16066108c2508aa1acc42788611b0115fe08e825f1aca06a4039416b8ce2090a07ec3a5023a05ac07e457d976a228c5de8d7509e10cce0aa843085ab0b5419943e184a60f82083c3c9020d15b63ad89e6891f3414247449583fa0aca147c28f05370b4c24a42979ae22afa117c2970536212a102c40f07e501a60348690821708bc3d0861880d301a42c880ff106e01a440d89890d2501a641e883710820ba4102883f131201a4085420582120812117c5830a1208bc45544cb984a10346bb86b311b2132a10dc9a7043515ae4308abe89e3268c4d384ef918e29a446c8c4709972afc427886087e72f4c1f9440d881a233222ac40d187110f65e08bd88603348418040ad815a0c02200ca7d06010b9e63c845484c301dc21e410b9036042a00dc01b0801010e021883e81ff0ba407f425984b20982010c2270041039e17380e6873f14f4265418b805615f40c542c385861eb2166cd67023107a60f484f109dd06d61a8839f059a06d22b3cd4507c9035618380d509c635a206ac0d501ae276a2abcb490f1e238469543ab87560e122a8c471013d151617185448237293c08d4423952e108a2a5cb9b08c5151613885448a8f2e8464945458722151a287c4790a1d14fe5f78d2a8317062c015404383e20e44021406d907e0b240368d56853f2f2414f8bca88472e6c2114421899218a21c0c4c90701062e2bf818a87d7108462783ea852720fc0f88391052514b60188ac08a4f2a5c12386e08137196c31b809a8a3f18dc4b144f58726188a277c4ef0c5a13d4274444d848e0d62216c7a70ad9108e54f84b28403080439143d188461e3a07fc2ef02cd02be5aa8b5f194a2d9c5d48d2b178610b431d872517ad01660578058801f004c00780ff07a1032626e80c91069110e5a9844c82f717d40bd420188860802283c5af0e021c1a276c579192a2e221bbc17106ed03b6076883689ab06f42fa819c83370714308819a8043043c01044cd96fe12ce190824687eb20dc4df85cf07e9046e5f9811b1a35124621b83ec84c3095c130803884bb1a9c684425784ae0972247c0b508610fb61d8812307d90c4e0bb8534800b294c189800488c72a5c1238a9f0b9911762608d0681f729f407d444d93762db20aac87b151d02b643d80ac816b1b7c54740b1816a02c2088c11102a9110640d87a48423084441f4169892205a21f7c11107dd0f0e40d848e86f314e430485f30be1047e011837881cf047c073421d857a25da08bc7f50439027e17181168137026c04f439d882e07141a7436180220d82159c75b0a2d0a262c484628383110422640fb86020e7203ec83d137e0acc43286df042a03ec22e807d013a00c404c8ac105121a9c25981c102060f420e0c11d00f626fc159869880fb26fc159883703820f0c41b81b30206067c398807d0999070607681c0899b206c46543c385de26fc15988650dbe20dc41e821501da2b0467488ed01f61a6426643b383660eca0e0cac110ca1b7c519876908ba0a2435384b30d32070408483c2899b12cc22e86a705110e761ce828889830acc43240c7907e139406344b3951e2a2c239449b88ca1ffc0e444698dbe11760568a8f0601042e085874a8203004c08044578f462132227c015001a2ecc2ab444388221c321dac123124901f6174807c86670ed4199443f803a00640d7803900e20474195442b8b2626e2212c45b0b31107e2cc85390bea0f5c11b84070a36344a200c0dd00721a22100cba1082208021fdc5e90d550fde03a85a687db0e5c17a8384818b031441f40c7907e0b2406343e7821e07421b0c01503ca0d821e8c33511f50f363898836878f11e4420416580ea05921e2c1bd0bea06821e0c8010fea0222062c2c90189096612c825680cb049c03243bd882610ba1dcc5a3083d0ece081819e873b02a4353437b8bf6154a07ec1ad01f90de600c801d00e50dce2db80e886e302845ef41198232018a0c5c18b17910d9e2d685b50879077610c81dc86bf182c3074325874a0db218dc06d04750c3e1718546861b20d43528652860706fc0e1884a85f704740d781a085f32a8c55c42f7908204d40fb42f39502091c1f842c788d6179c11b42658cba09920e7c75b039d0a6611b84a708ba1722145c725123d07de42083b10111077e0ef81f683632f2414c8bca818b20fc03a83970189065e41e8b5f126e225a0c8c8410b42059a0aac3f707f500c6018815505d221020c5c59f179505560aa80a5144505560188a23014e0cd20a5c0dd0cc1028e07085a68063052c0188223107900c60a58031045206640cb8191031620dc398875b1082347c41a80a3107e187c21b808901b21dc40aa868881471cfc051414b836220fc0cc8197031624fc0a580a7014a02842158835106e17e4145883d01d21b4c2c880e105771edc2d3428d8a7e1632145c1970362052c41f881b0855052e49f828d0bea066466f849b0576065c0c581b1107e06643db83a5029606c441f819919be065c06c828a8297052c04e82c7106e03b414642c7811223d43f081548577) (q (ReplayFast.packedGroup 6 0x134404583690b9a0d440b9872f04ae053416f87e1045e00dc272413780ee047411183a50eb604dc3fa853d12aa08f4124862709ee19242d58232826f0cfc66f834706960da42e68351026e1cba0b3c06f0a62092209bc2d305620aba08bc835106e03a640d863d0eb627d432b80e881eb0acc11940af976a20dc6188c2100ae30fc620837f0f3e2e8410b8ba912222ef42cf409f823a0e9429087ab12aa01bc124814f0b99015e6a0805680c321041c7827705d20e9410a88e91362036408782f080af228c278857d05162442000c0010b2e20dc000884105d20e4c5cf883f184220f45408d871512347469180a9148e30c40948bb506fa15e439281171b2e2b0407d86a7189e23f45198cfd099a33fc584805716922d4c6ad870b184200045da883f0e4a2e7c68e8a811a46361c054883d108220dc1c982e902520df408b8d9715821a9c07d8a890af2291c47e8a3319fa133467f8b09113e015c5a48d5b122218ec5a98c4f152e133c123878f17522ef43ca8d8507e609fc2074057973e34745408d231b0e02a441e883f0002210441b839305d204a41be81171b2e2b0435380fb151215e452388fd146633f42668cff1612313c3928bb51862308441a821506a62c844d88cdb021a043c6ca8471038a185c4568bdf099e1ab4241875b16962d544f18d4304a215d42018d630bee015c0de81730d7e05b2000c835106e120c41e883f015e00041f1874f02520b841b2809f01ea00d458584a904521f043da87c51982338467785b31a7e018409b40f5844616b41f38550806f008411a4001815e0b8441e8365107e20d407a80010e8620dc1918617161e120c3a88b0b0452330467784091992191c60586e8800303d405782e1107a0d9441f8835044600dc0b3874f198220dc58784830a461d440004167907a0f8c05740f5906a20f441f80af02ce03d41f18b49048e2a046c38a89152e2a7c17088fd13221d5c5a98d1d1a4602a42318b9f1ab60c041658ab71612291c5198cfd0812313c5ef832f0af2132c5d4878f0a4e1db456085f9091a121c40d894e82cf03d405782e1107a0d9441a8223081220dc67782650fea1dfc159847881eb291c540883d173e15e40578d871512347469180a908c6091c07a8bdf106a20fc1f1830105962d2455b8b0905c2313c47e8a33152e264454f875716a6356c67e8743065e132c5d4878f0a4e2b041fd816681eb20f44d48d1d1502348c6c380a906022a2423182cb152e2a7c12380af0af22e7c41f8c21148e20d441b85cf0efa28cc4c8875719fe2c24392875b01ea05a61f1883c81eb2d242048d5b16a6313c4508bb5122218ec4df83f10f1e2ea45de87950b020fcc207827f158217e440d8191090e3362057c0f5106e02bc3e487c1106a1dac3b686a9107e1d0c27585b30b8502be41a883701ea1dac3fa883f127634745408d231b0e02a41808579148e20d441b883d01ea33a45198cfd15122dfc2da82cb0ed61db43548c4f0fea20fc3928c31173e308454b8247023a26443ab8cff16121d3c3a880af106a1dac3b686a90e9e1d442048ac10a5a14e42fc8611090e05a41a284790b7a15c468540af899e2d5431e8d271a8611e422288f3039a24043df862d09d63294057866d175213bc5a48789057e1e5207ac835106e20fc07a8b0f1b1e20dc6c180f589ae2e7c54089a91b0e2a2468e8d230152118c18082cb048e2a5c54f883d01ea14b41908cff161220d441b84850b9e20fc3928c310af2308452383f5137e2ed4293889f16aa350c488863b06fe313c51e88c714660f445d48bbd0f2a29a424444d7973e2a046c38a891a3a348c054846306020b2c1238a97153e03d4296832119fe2c2441a8837090a20fc3928c310af2308452383f50a4e2d546a188a1189e0f445d4878906fe18ec27787950ea9133e5408a4707ea149a1bfc8350e9e1d442048c3f188218b43cd857509ae104c20184d30dee10bc2ff861b06fd0afe13f841081eb20d441b811d107e03d42a98835081203d41748d1d1502348c6c380a906022a2423182cb152e2a7c41b811d048e1fd441f8725186215e45cf8c21107a291c1118bb5044a0afc56082d714660fd4190852709062d2c67f8b55189e26fc5848d43113e24441e8863b17522ef43ca8a6911ae133c29e8537136216e466f84451a7d133e41a8837023a091c54b85cf107e1c946188579173e308441e8a81148e26a41a2862d0913311c5af84cf081612222a9c4a9161a1d6c24187b50f8a196c2d98cbb120a04de2868345026d1226621840f0b050afe111883508120ba429c85f90c2233942cc8b3d147a340c2a940f5973e2a046c38a891a3a348c054846306020b2c1238a97153e20fc3fa8837057e2b041908cff161220d408e874f0e4a30c42bc8c21148e0fd42938b551a862284627875b09061d441e88ba90f1218ec07a8b9f107e1fd441b82bf158215e45408a4707ea149c1238d8715122a5c54f832116aa0f445d4875481eb1e5407a4345906a100c2c68c0a857f20d43a7853900fe18446728083068a089459e87d9057d03d6277862d12a6163420140bb906a122433f40018c7a102430b851d0e8634fc000864701761ca407a403785c20d9411180368ae71f642b945cd82860cac0de82428b2f165c420427f935220d441b89bf04fd0fd64d483f5106916d62e682468b67) (ReplayFast.packedGroup 6 0x9dc13a8955162220f41a3835701d220da07ec83500023442074c8350e92000467a40e5907e0b8c1d881c081bf1ffc28e860d0531029e053800119d902ee28f8592814f20d40538cd6815f027c4d340a7906e000460440a586c60d341a440a387120eaa04fc7551ae9022e3d480e480e7205c279406f84be098c03781a9029501be1318d690afd018627282b7055d015e06c81250ee101461748382807b1fe4346403782b607e411a402d9aca0b32000c835106e20f4000831c80532a5c12389910ead009e0138234804b0b642ce85b08003009441a883d000220dc20487490b5a120c170836507c623f4014822305ca1b3c6778cc1007a027c12484050a5e07541bd862704b600da014ca811b0e2a2441e8001004a15e441a883708121d240c780e91582291c17088fd146633f42668d1d1a4602a435383e316922d4c69383a50b9e26fc01685570f1e2d7c5ef80fb156e351c62785ad048e120c19783650eb62c2c114864519de043c248802904fe16bc54b8b7316ea073c30b84590d3e1e0c1ec4037841a1772016c2470af22a0452389a9106a014401683f0805330845da88a313462eac5de84cb1aea2e844d3840f0b3500961238029004a20dc41a84830b9e210400082e911ee09d413b89550af22ed40948bdf107a2a044d48d871512347469180a90602291c3a4840919662d7c6278061068e28cc5a48cfd0ece2dfc2da8d09148a00dc012802910820ba441a883709062d7c41e80010eb601845a48a81135234746918d87015215e45448a471a3e32cc5198cfd16fe16d452283010ece342462788f704ea09dc4aa87cf0812173c0948089176a2f7c1d281590c2e17344df856d11f21edc02883ef0c5a2d546528d3113fd00de54b89910eae34c45a989bf07e232944ff8c3f18820c2c3cf879d061a1a940de8036807b255439e8644806f12dc03b85a6805300945ef8001074a20f45408d871512347469180a90602291c41a8247023a15e441b85cf090600a417483f516fe16d401e82cb19fe03a46278b5f195a34c401b81bd029626fc0288b55194a35040574037804a20d45408d871512091c41e8001148e00a41fa803d106e347c32d8483130a203c40a80e91582313c31e84090e92347469180a90af22dfc2da8301059633fc174811d17be30c41d28c2112f614bc26c81e900ee015c0b985cd006e19c448c4057823a00041d28835107a00945408d871512091c523802907ea00f42048749106e14bc03b83770906261440a880f12f607a46878d1f0fea347469180a90af22dfc2da8301059633fc5af8cad1a6203a45608c4f11320ba41778bdf186230846a48057106a1d24297807704520e940f8867104860c442d386c7035a1d1c31f830d11a60e7c0ea405796922d4c5b38bef1a8215f45d48bab174216bc05d853b099d0146560811d148e26a4267878714660f3c0a982dc807b15e45bf84cd0eae2b045c4802d87862a5a014c835004a20dc241883d000215e408e8bdf18620e946108a811b0e2a2468e8d230152291c3a4863d01d2313c47e8ac116be28cc07d86a719fa34242668cad1a621fd43ad89851a3e2054407865b005a06f42ff811f00a22ed468f865b0452120c4c2880f102a1d6c3fa8b5f189e10243a48bdf186230841a982fd0ce2199c66d80e10aaa1c642ba8571031624bc44f8ba11a5a244401489eb03d20e04274402989e21f043e2802908a608dc01e8a1c80a32d245a980510d5e27ac22d842080a300dc3e087c50052014403b84a50b4e038425a83cd143900b60128a47107a000461888350af220dc31e80e9158234745408d231b0e02a43538a8911fa28cc67e84cd01f634245af8cad1a62347c32d82290906261440788150eb61fd462784090e9204745ef83a5184210144bd8d0f0a5e13640f4807706ee00b45a48b5316ce2ed401b87c10f8a00a411b85990a1a287405d8ba11a86228c4d188c700ae05dc0b9849b1a92149c5f785af1752103c5de87851aea086a02bc1430b9a03841ab8cdb1155014641a8d1f0cb61d6c2048749090612dc47986a50a1a287201bcbb516be2d9c3fa8cad1a6200dc02b852717de147430b868d08ca153432884390b9100b60b582fc804b0004699883d044600041d28835023a00b417782eb05da226436780510e92102441b863d09061fd43ad8225004a1fd408e853d12aa08f403782490c4e177c27b86a5046616ac0de85310f550096325852103360d0c02d897b061a157c26d84d90a2600943908629086a153c3c9845680a3047406f81ad01fa0aea01bcb551a4e351c02b83d0805b047441e822300020e9441a88fd08121d2408b8037090a029c05282ad054a00b441b847f00a21b3c104834112aa03640a3835703461a1c0de81f5096201dc36687ac80a320d43a48409107a093c0f381fd0fea1d6c159864f122e241423c8233040e01442ac859912f612dc6608555037a01dc0514037823a0e9441e8835006e047441e8223074a20d412781e704de077c0fe87f5011606f4290814b00e614f412888370c7a1d6c159864f122e11e411982070e8e156411b8cc107b5022e3fa8835162225ec41b863d0eb60acc23c8050806f00dc0de85210f56059c4aa4037906a045c41b84830c7a1d24204811d04460e94202852f12f601dc26e8377026e09cc44982a712aa0cfc66f83470696))) (q (ReplayFast.packedGroup 6 0x2e7c5a48841147a28cc36b84690eca123c3538ab7199e2f7c5a589db012e33f4211402b93823254211802b012e30c46b380e4812f2d245228c931222269c61089a3126602d40154089888e185c3ad87ff125e172c4828c0a803f2ed45608841147a28cc36b84690eca055409a82e9070e1c945ef81b5071e02240f9827704ea0a141408801075e30c44aa81ff068e33f40df816302c20544105815b0532152c41b86c1084629143ad892f1266094400f85f70182025a05acb7118622ef419780b481932adc153402b9692356c4998c21134624444d3868b14d230fc62088d70f3e0ce42e08267157e2dc401540b5918235e46bd81a880b324cc00f402b9ae22ef418c862a803f05ac29f8208803720f441f81b517422d240348a47003e20dc034881b0366006c2f087f518622d245608a330dae341c234876501e602d421886a7156e2a5c2bc8815101e2e8441f8c2117be291c3ad82a5135633f42118bb503d6268c5af802b021e043402c82e9026a10dc066823d01320edc051c74d13a101665a489331742356c0d98a3300d2291c56086d71a0e11a43b28ab70af2308408b8c3f18820cdc3ce879f0672138c13389bf060e2dc40e685af019100ae5da89ab186220fc01582e9026a0d1c0ff834d038606fc0d7819f013a016441f807507221bd421b81e701460b0a015cb491742356c0d98a3300d2291c56086d71a0e11a43b28ab70af220fc0da8c21022e30fc62083370f3a047427189bf03fe0c1c0e18256803f21041c7839105d204d451e827504ee0bdc0448a3312aa30c42bc86d7068e341c1a68131117a204c2f285eb103220dc4208a3d00d205ec1748539026a0e1c10f8347069a032c51986d71a0e11a405a83570af220045da8b4917be291c3ad8c0b0056007c54b84310ece04443ad8749051a0aa406d8a1c822326ac67e854b156e333c2bc8a3310820ba46108b49137e04446ad89110d1630fc62086af042e1e6c22d84df0bbd007e67b801e826321041748135070e20fc0da8391043e032c36b8469016a0bdc618838f04ea09dc4aa8bb501122e846108bdf158207fc3b281c502c602fc41b89bf152e10c43ad8c950d4e108c55b8d5b088606e46678911060e1a2c4d584831216134c31640cd821a255439e824f03ce12544e840c9934e080411a40bf83620a7c181405980ae03640a68688803720dc034881b0366178441f8bb505c22d245608a330dae341c234876501e602d421886a7156e2a5c2bc8815101e06d45d08c2117be291c098810f021a09b45af82a5135633f421181eb1ab6268c0d7811d074a006c15b89bf038606fc12b830713aa274c20c80cd0186032405f8059062a0d341058139045e0a0a15bc63d0fea0bec24e8121049e164c4e882b308c20d9c3bf876e8263206c31a81310442220c07342a59a3e171c2e140e781ce1bd2079c81b00d203cc29e82a5106d03ce2f080f3023a07fa0d9c1b3020623f4007819f05d60482136c391086e0c3a12bcba1107e2d24477809f177a269c12b88c101d22f245e5829f0b5e1bfc13642a58b16185c24d875b18160ada098c635026207fa079c58b038a20dc2e5849b08ca1d6c4a580f3056d085e61f8c410f3a0c2420f41b998422ed45d08173134623bc152809f177a30fc62089a706721e7c534821711ae23040dc42d588ba291c5198579192a1892166c9a7041b268c10642bb977a09fe21e827e80d320f403482ba857f261424b89850926150215dc36b021201ec3228131826204cc39e4243843635ec1214117948a35744998173015e268c6b28d67022e083215bc7f90b761452158c3fd107e20d405388370eb6120c461890b0db60d4c1748137128909fe3ca827e815f062c4d18b71015e0832153cccf1ab60822152c8ef1a9a0a5a14ccab70af2152a14bc09f03161a2a0dcc5c103722afa148c2ef06910a2e4aa819e84ff18ec106ca691af208320c0c1810acd09ce0c083e484df206c1b9426582e62ef448889a311821e5412bcd7b046a090e1218d7c84371b9c46b856304360eea02dc7f100b5090e206820c846b1b9c46b8563157e086e430862b184224aa106c5630b8a15aa104c9110d1502b669280ac840f055405641f99ab212ca0fbcbb502850736488809f0e4a07320a1c143013e2ef414840d18eb203420f9c2e303ed07ae0b98d5b0af2108a0b3c72502cd07a60bc89e283bf17643cc853483ab2d7c49941cf898e130c25c41cd97422dc20dec4a7046e14442e441a98b8a06a414b41b99ae224ac315418b976a062a04acd590b6900964208095004906b61b781c305a9046e22e84c1023506a662382e68337309c61a4191989e0e520c7ccb51145062e69488a282e72c24451416d996a227a0b5cd29113d059e69488a082b72e6c239415998de34aa0a3cc6f1755050e5f78baa81bf102c41e401f8b0a037a00dc01f003501460288840826f1fd40dc411f8ae6210208cc56d106d045e07e89a680670d541708032814f029c08e40fd82322442053c001107a029c42088350e920e6c28080a707fd03a646087cb0401029e0008835014e32cc20481f305d2142441a84090c0220f40f540a7800220d40538749081218042a480e90bc2170c68f8836814f000405380e9106a1ef43e08837095e20fc2a282250d4a120c4c140ab815610a2074c83519660ba407e8a6d0c3e) (q (ReplayFast.packedGroup 6 0x82c1b185870522089469e410b838a1962083c599046e144c18940ff907e1c1c6a486f106521b541d485d280a3093c38d872b0e5220dc3fa8b4b12a2035c32e80510a7216dc03f8d3d06f21e9c30c81cb0a1e170a07ec129014213e427f80f985360c0a06dc24715022b0435389bf01b63572076c49d09320682072c0ab03a9037600281af01ba0fdc08e40db82360d6206ac1270c5e08c2055cd1b148e15e405540d1823a069204aca810982348c22e80a9148e28cc2bc8c950129033e41e8d5b042a2d2205dc393089d00060258000814701d40dd83a30289012e41e8835162223c4051883f072e02ec053804a819b324c5b88296817702ec51e80a2817702ec05188350c02029c10a853305d20d4c49483e3026e0ac40c140bb8146029c10a82ef0f8223b41588c6c8147210441a88370b8e1d6c58f8841102a20d441b8483014e03e204dc8ab0ac21c1418f4089970e022204bcb5f1ab9022629f8b5d02b101b60b6891d02d501a6523808880b3206c66e86fc80a32064068402b8356150a00fc427108100160288cb3003e001441f805105d205ec41b875b00d214e43088c0b026a1cfc04b4005800a15ec0154051908200ae076801f800a007c4208baf000a007c0508841026a13fc41e810f021a11c44208241044604d4050805105d213841c680a50536212a00fc005107a028441b80ff0bc218f4015883f0eb61fd4086810f000a0284272801f047a04cc18d80a28057026c06d401f821e0cd4066401b937e20dc54b8b7101aa3582002c00501da20dc00f80e5003620f410a82e91362043c0868437000a1fd402c806d00550166087810d086e0ba400280cc803f007c00285e100b101f6522893301e5016600287f70b1620dc30b875b08ca01642e5894b1995007e072883d158202ec610800500360f8c618821506a607c41f08069148e28cc36b857919f60ccc3538a970bc2095403e8bdf106e26fc00f8cff095a0afc152802b0c7a20544d58ba1176a2d7c6568d2d031e041c085820d0222269c06780fc82232ed40c7820d01e6269c5c38911060e2f245e5829d09c5042e61f8c410d5e09143cd849f0aea101c1de41078eb619dc333867912c6124c39b40f3976a14fc0e6818b059903ae5cf883f082235d44d386b10e1e08d2072c837000a20fc01540db885608ca05ac03503ca0772059c1ed0471024e08a800b88aa066c46b862b03222afc08983ea800b006c002883d042a002a044ca3309d9001600280890c2220da044c83f000a20f400d8069108204d41748353129228f42fa853907b220dc24c80b4808715d42b4401f952e0b54259400590820ba4002883d00361d4c33986710cde19b4114835319b6036c00f812f0015007e284873480172104174838f185d001600d883d042a002c41f884106a60ba40f883e1136220fc420839103e20ba41a982c9021e043421b8043000a0a4a005c01f107a20dc00d821510820ba409a83530e7e01a40d9834919b61ad438184fd0eb61cdc04b8c0b01b60714005860b098a11b41e2810b0971007e39f80ea8037006c5108093107e022400d81110036024c41f872515821cfc5cf8b4917be01a45238a330af20a1c36b8d0702aa081c3b285971862308400f80b301a6144c28485710c5a077c41b89bf0eb61f742548c95176a1c2432d89ab02b6124c48286a7005e03243d387a9020d036e20385750a560152055cc9503f1024e0558093144502ae00d80ab057e20da055c01b022220f409a80db0126178407285950b86006c1c88135061e20dc01a8277130a18f43ee8955093a258c33d867d09aa03cc05541118766175a079c0e10a49039609a80db0126006c17483a70bc204d41878837006a09dc4c2875b0c7a06544aa80ab093a124c4b1865b068e1354070873906ae19f429240db906e024c2f087f5003626143ad863d032a127424984f712c6093c32d876b0c8218cc313845b097a130c3ee87470b320edc33d867d0cea255421784d50a9e122a049c09300362882049c84100360ba441b875b0e1212742d2405981ae034c05986170379015620383ac8037006c044883716be01a441e8841026a0ba41c38b490126006c06d817b1582291c51986d71a0e081c3b281550e4a02cc069862d064e30845ef8bb501e608a432d872701ca02744df8c9502b61a9c55b8a4500aa14f44828cdb19de07fc0e8828906a20da40df8c3108461b0402c40558452144c42082e90a1215c401783d708ea1e9c3258d03045617f408685550c321d2c335805481cb08a4034817b108204d427f81110a26210409a82e9070e15c401783d708ea161c1e280e5069a0d440e1868e81e701a4049801b01b605ec3ad8841026a1cfc27e873701e6044629e80ff835e067a079c5130ae200bc1eb84750f4e08ac2fe83c50c3207140e7856e81cb15c4284851303be0f5c38187a709f5036e05d81030bd6030607f88fb107902ee0d9883c8127006c04985e3117a206c2f585ed01fe20f442088fd026a20dc05ac8410e7e163c3ad8cc90a0a146c04bc92f10020f040e040938036007c044c8370057178439f80930056178439f80931372147c4e8402b8b2a02ea00fc841026a2b0403485790e4a1cfc6108b4917be291c41e8b5f147a28cc36b8d0708d21d945da801f173e00ac0348089106d00ae24786a7156e333c0158bb50e4a) (ReplayFast.packedGroup 6 0xfe437787030f4e075a02ec04b002a255401a82e9035e007c002812900ca0e5c63f838502a20172032c007009614f408181090216302c00a8955006a0ba45a4801f000a2a0452380ad1a4a15e451986d719f602a43b381af17be091c0948c31107e2e7c21f839302960ed46a48bb500861cc441e87250ae22b0427c822116be065c1ee86a7137e058c0a88cc103c2333c64a80ab01ca2a5c29382c106ba030c04b8b710b5e26ac61083d512222ef405e81db13461d7c005401585d22d2400f80051502012c0848a47015a34942bc810314661b5c67d80a90ece001c0d78bdf025230c400a809900d62ed43988ac100361a9c4df8ab7192a02ac0328129072e09dc08081610709019641f8b9f0e4a356c21f839302960cac6678b5f122235240a980e5134e149c5b889c50b5e2ef420780bd0125017639882fa8097007c0d78129011e001439880fd03fe06743da87c10f8a20f404e809900ba01940d7801f000a04a411f80d907be1dc441f814d1992012c0a4406584621cf4116824f006a18f403280e1096a08cc2308261076a05441954065806a20f400f87f5035e001409483df107e019403b841d11e607d466481fd0ab101961c98140809711841304007803e048c003883f07da09dc01a804b12aa20dc07387308097001c41f83ed04ee20f401a80a7042a0bd41b28ce0800b001402540518fea1ea40394007800e20f2019c0230035001e17a8007003e27b40008005035e08a4019839306ca04a439f865b198233bc0c988370e621d6c1d883b5006a0484097823d00d6142c50e832b01c205dc02a855d0a3215c438187730a69001e41b81690eb6007c03281af02520bd439f86690d061cdc24e8051079614f4086810f107a001c00f8669025201940d7875b0e7e1cdc0288005021a14f43e286bb107a1cf41c9850b01c22d64229894a800f0d9466083b1072604a400f80650e7e1cdc33487bd0f8a1ed435d8005035e249401a843719c2142c070892d0e7e001c02a82370a1a252c320863080cb2c3441a40438eb6157201ec043131e00f2011c83d06a6027404c805d031a0d1a00dc1a103fe04340904003906e126424e8113025606bc0d089df021a043c27f848302622d7c0118a33022604ac41b849900f6291c24189ab19fa1b5c68385791582001454081f9023e0af45a48933054612740d781a109fe007c4ef810f021a03e45cf8841092e04ec5da8065049e08cc2a6800300362ef2001c11f056a0a8c24e8113025620dc2418499035e068427f801f13be043c08680f9074220f411181c3038a01ec01180b1108226fc00289ab1582125c09d872d0e2e16740018a9701be01dc1958175029e1cbc10586c306c60dd2032c1af03420014097806b00ca053c195413181f220fa08fc725022604ac41b849900f6008c00289bf012a28cc36b8d07148e05545608a8101f6120c4d58cfd0af207e467f849d035e068427f801f13be043c08680f9173e2d7c6ae8d6f184220f40e280b11082125c09d872b0e5a1c5c5da811f00ee01ac097824f046615340018a970a4e262c5de80de823f001421f81c510822a040d78579025624c420d832b0bee09ac0a984791696302c59e852716b2262c1198111038e041a06fc725000a02545af8a33148e33f436b8d070af22a040fc8b9f1aba2ed4488879502aa03ec67f8d6f184218ec1238741176a210452385791466016c5a58131023e2cf43ed82430f4e0f2406f80bc820f084c08340f98742070c0d78005057201d427283a50f9a0cac07c833103de053c1a683170d860cd2098c84108f2338a097c1af0515049e24988368227044c00f84e6822f10440be41138e5a007c3b088410eda1dac501402b926600aa088cbb50e4a0aea060c6ed063e10b430c40bd907e2e7c39282048047008c00084668047007c42080230b46168441b80bd107e110205ec0230002007c0c388408047040c060401d817a137405b40198032008c00e8048818b20fc21b80c480b71ea402d40fd906e023c4c2403d88d600f207cc1ef045e0a52058c53d0a720672015ca8100550246175893e811f127424c819c80a312742f7819c808f02ac5b881d480572dc40c0898a803f00040028129035e028400f804700a200ac41b81371a3101fe1dc8232805720dc3ad82e9000204a41d08393107a088c050808f000204dc06b80d307420ba441e8223005620dc36c8539115e105c20a8d3d0002001409481af014220dc35a87a90f4e161c1348d930b7e249403f83af0122093c05881fd0732096434040b18c9e1b7437586ef08c21644029409199c201ac3cb835a811f2ebc27c810d021e11c417f8091014a000409484e101f9016623c87790a2d014600086e30002023c41b8c0b00570004050810b106d007e00f8001014220dc085887e803f000405088370e3a042c047801f04e209ec13e883f12aa2ebc240883d044604dc255401f907a000409482e90742088c12084e102260ba40008005025213841208925076202841118801106e1c7408583a1072612040588837090200ac000800502520ba449283b107261384120801f0142088c400871d02160e840d787e705a61b9408882cf02de06dc63f806b107e2554028805880570ba4000812909c2090411183a101421bec1a5802b01f102c615782b5016222a416781108227029407e41119096)))) (q (q (ReplayFast.packedGroup 6 0x20fc15c83a500ea07bc03280268073176c23d811d00020aac15681af000a0ae41d083a500ea051423b84e5021e191441e836906c600e401380b9011a08ba013c005007224c405c811d009e009a032c0a1000100e63ad863d007227d432d8064815b14fc0184007800e03f2008c0070021028e003826480ff001c03f403d800e00f4420409b800e044203cc00700f1025600380ea8117001c079407d800e01f2044c0070419021e003827e8107001c121407b800e086a032c00700c90096003802480cf001c671404d800e013202ec0070d390166003805880b7001c273404b800e012a024c0070091014e00383c6806b001c01a4033800e00ca017c007005d008e00380228073001c6624019926629145da80190071014655b84430211010e41f8b9f1ab6175200ac015107d00e65da802c8063059c064402d839a00b4488402980ea097c1318d691aca00e200fc14701e1006654081f91266022413980e6800f20f400382e906a608541a4883d06ca30c400f80051502001c41e80290a66291c692835305d2085466d8b21026e2b045af8031107e1c945da8b9f18422f7c51e8a330dae341c05480970d4e333c00c80430a3a00c4071404381be24446ae809301ed00665cf883f0262007c0028393000230845ef8a970032036c41b85d5169627ac06f4029907a001c10a8a39107a0da41b186b50002007c00281310726010c00c8247150200c441f86d9148e34942188a9700b630c40568579000e0d4c03382e916be1c945da8b9f18422f7c09b8347018a14a401480cb138228cc04a82d500d21cfc1658d090eae333c6ae89a30baa269c0898a69010235fc05a805d05e617144d589eb04b617e42468409089605e425d4043806220fc41e86d9000e021a014c001000a0d8405d8104800f014409482e9003e00141c98043100200c441f872519662ed4560802916922e7c098800118422a045ef801900f6016c41b89bf148e11743ad80951862349407d892d13d6001a028cd1d003e00145408d23060200a45a48031173e20fc098800118422f7c392883d16be1b644998a471b0e15e4054876703a635642da8ab71ab617442ea89a3134e044c0408b711aca35a40414029906e00c441f801f000a0e4c0008a81196628cc028883d0db200a429c8053021605744c486eb0116038440985e30135014643e8005024600045408ac10af207e467e807b148d00c600080750726030c09480c105d2010c09880310146014408781a702a10306000807501460e4c17480c101b209d40904131835e0002095ca810a7e06040ac411f8f061e0436e411998160b1a08ac11d0b51044e6108d7b1afe159402e402b950207e4015410b8ffe1a3200cc123003104265da80e482032dd433280f881ff01d40f883e1083503f6605870300fd03e65ba866301fd03d63928d6e802b2e7c00a40f1977a03a2073c53f039903960b6818f0e4a151a064cba1176a05ca057ca970899028e0d780cc8107048c27a40398072028c0db402994661b5c6838579148e33f46ac802880e7324c03980ae80130024107828e80df0474002806e80bb020c02e8562800f001c06440df800e1a2a06cc0070b49035605085d680db01b441e40cd800a10ea062c123000e0e2a061c0050d890306094800706f90226044883c816b262c41e40ab800a10fa053c005150234746914097815203ec12e4093946602aa041c083157d023e4aa89de810721840038d7080230044420407f8aba210203cc7f9108101ce00380cc80cb09bc420405d800e170202dc0070b2d0136026884080b31cc44204053800e04f2028c00711e9012e1018840809315344204043800e1f1a01ac7d9108100ce3d98840805f20544204023901e210200acb710101004641b883d0db22d2c29c861100221fd420a88af12a1004630885390db2302c021875b0db214e438187f501e20164325810300221fd400385390e06016404187db0fb218442b884510f4e144c02880c10dd61b242f980530a060f4c1df84bf09ee01fa008c079039616dc6c5400d84a211aa005cb4b13d5001e41b800105d2002c0d78007065a003441f80150fea2d2c461853912a2004200ac8c3021606bc094819d0a7a302c021801196421c0a006c00b0eb600340088034801b06bc094801f000a31fc003800d003e004c00a400d8046003400a4023872e04a411884370202055c1c240158e6204ba003c00b035e001404e8099000e0e5c03a875b006a0352003c031003e04a403d800b093a001c41f8033004608640ff853d002a00bc6644033835e04a40194035859201d41cb8017006a031410c847d03c6190c14a86f3094500be3fa82b30c8602d200ac7f5169614643b682250b322c84017400b800e2d24025853d0212040c174801512aa01740cc8ac100160174025801512aa00d412782e9003e18f400283df01c21fd441e85d704421f140f384b503fa03d2005c83f173e20f4110801f000a2a0452380ad1a4a15e451986d719f602a43b389bf012a2adc0558d5b08862d7c4998167107a325424e8bdf18622ed45a587f50eb6175c39287c10f8a244411289a70b32271402480e1030a1c1c5b88bbd1182002c08a840f0b5e149c24d889102320f4c0c440498f8a1d6c3fa8035049e18f402d81af000a04a425a88ab0726052c0f0823300920f340e5825103d2) (q (ReplayFast.packedGroup 6 0xd946778837004600bc08e801b029a054401b8251115e114400685610c5200d409f4015865601dc0158b71013e00b40008003107a0d946778011106e06bc08a809f134e2f7c4578c0b002900b631d8113115e302c016801517bd00b65cf8b4900220014540800315822d7c41b8579040216bc3ad805b08de23fc22d852702fe00cc0e44027907e2e841928d2d1a922ed40288b710eb600b4010849d01420fa45ef8527004d00e6000883d002216b45a48b5f000a26fc0d7811515022b040498933148e28cc64a88370c7a02ac692811b01521a9c522809701f604742bc883f174201d41928d2d065635245da805102ee2dc40168021014204845ef824f004e149c024849a8057000441e80ab106e00965a58706802b1c7c03f4009906e00ec03f40038002005441f8009004a000c37e825a804b005441f8837001219a200ac83d0002005415c801101aa001403a8009023a06bc1d280cd065620dc3ad89f50f9a06844ef814f021e0924272804e802b002441b875b130a347c334861d0002035400488370aee0004008811d035e06840e28837000a034403a83a50f9a0844135804b039e18a4482842508a1004e0a981a08013002400a883d06ca0dac41b86b500f2016428e802501de004a004c001002200244df883d16be00541b58a4708ba0d946188039152e00145408ac10982348c0548b9f01b620fc04b80f5009a2d2401f88d5038a02ac41b86b5048e04740d780b1079628cc0348c9507ca00ac5ef8052805700040028ac1173e15e4015811d035e025407c85ae809b00041a98039107a01140008011001220fc0028a81137e13046918ac1002a20f41b5845d012e2e7c0548b5f148e2a5c06d80f5015e00e40e28365106e1ad4123811d035e0f2c058806907ca02d402680538e36001a022c09d008901365ef8c31013e269c4e2808100f501160008099031a1b4201cc001002204740d781a101a9004e03b81d9009a08ca004c05d152e00040088005150226fc2608d23080206bc08e816500ea0054114824715820be435382cb107a2d7c684836b06ca0d8c1b480391692014c0228bdf0142277c009810f09ca0e940da8009036d0176000883700ea005441e8059800201e435a8005023a06bc1b583650a3a009407781d90466012422f81c902ee0caa029c001035e001408e80751ad2359420d4045800200445608005048e2a044df845d12060c8449984c11a460be43538cad035e047403a853f015a128403483e50b5e051c04f89a7138a01645da801e8073004400a8229107a2d7c0028a81137e13046918401048e0be456086a70596342401c803f8002035201cc00106c600fc5ef8255158200141238a81137e130469182f90d4e0dac22e8903064232b41b28c31023a06bc0cf83b3067a0cec03483e5170e30841d280ff049600e201fc001035e001408e81650142277c09681a1021e0c0c169801300c100761a98374802b00040088229176a00745a480d500421c940558b5f15820014540811d014e26fc0d780d1148e046c05486a7148a025c0d081c50cb6197441e8041173e04046678c93002a00fc49940158002004405588370eb62d2c4f58014808300046108011015626fc41b81c3148e2ed45af883d000a2a0408e81af0af22b0403a83a502ca1284037832b1466024c0728153029e32544998a970256149c0e685af0c76050c0a38113177a2d2c07489eb17be026c1248c3105ca023a010c00116be2b040028a81023a029c4df81af01a2291c08d80a90d4e291404b81a1038620f42bc883f174201d41d28165036a0374250806f065628cc04980e51926054c0a78c9512662a5c293802b039a16bc5de840f03ee271408980e907e62f7c05f8063049200840524029800206bc002811d02ca070c0df802907461b0201fc001137e06bc00280d501a2291c08d883715022b040578093004a119c0ca4015800230843928bb5122218ec5cf89bf106e291c0028a81023a15e45608b7101362ef4618879505c2020c1a48015017a0d545ef85af1466277c64a853d0a4e001c3bd805c803b00045da8b5f107a00440028a81023a06bc5608837137e1d6c2608d23003a0af416882c5059208745ef883f173e127409380ed0e4a03440df81c308ba025c0548ccf0d4e00fc4888d5d19aa0094057403f87c6011200ec001107a08a4002811d035e0074020807100d60d4c1a48291066a019c01f83a906da188c21980b2808b269c618808518420222020c001003a02340088005150226fc2608d23106e1d6c41e825516be08a4123811d035e2b0432e865b0ce619c406a80d1034211740e2809701521a9c61080ab06a6106c19585f703da0d24135824d02a60bb411c8a97015e011401f8cad00d20cd41f2823d170e08cc482808b0c8e04640638bde803b000441e822904a20104129867102d20074000806b06a60d2406a8020803b000402d8011106e1d6c114811d035e197406a80b7003a06845888d4f0c420e7416b89df08c20e6429e80530c9e1d1c1ed84488043008419a408d907a0f8c6184065800206bc03a80cd09c9015e4aa8056804f269c4e28bbd1842044c05182a1004d0166618807a809f0cd4118873d03c1005e170890c802700040098017024a023a01ccc410115009e46082011792141c5e54011802220dc02c8001107e0ae401c8001035e) (ReplayFast.packedGroup 5 0xe000805b0022000c41b875b015606bc08a8023005e30fc62086af13d60c1422d891719b6161c314877506be1322003c001002202ac5608005150206bc08a8a471a4a26fc08d80a90d4e2d7c5a48a45012e20f407d811d069a0d441aa80931266001c6188c21001600040038c31002200144df81af022a2a045608355012602ac5238d25023602a43538b5f1692291404b811d184200341fb8325061635240208c3f03420dc403e400d8002001c6188b4916be004400289bf035e04545408ac106aa024c49980ab148e349408d80a90d4e291404b883d106e2e7c69680f5001a000439f80ab000a06bc41e811d1ad235946b387070836188c0698077075211ba006cb710011002e41f8ba107ee0c94696830b1a922ed40288c3f16e201cc5de8bdf010e028405f81a08013002c04d400780022d241aa8899015620f441b836519de00244568413007200340008c21065e004400289bf035e04545408ac106aa024c0558a471a4a046c05486a716be291404b8837023a01d41fb8325065603846a480410eb60684050805b17be24bc496807d000e035c083400d907a20dc01280010022001454081af022a291c69289bf02362b0404b809316be20f405486a7169229145cf8d2d01ea3084021863b0e4a20dc3ad8bb5126628cc64a857916e22ef43ca80070226047c05e84650b110026000883d16922d7c0088005137e06bc08a8a8115820d540498933148e28cc64a80ab1a4a046c05486a7148a025c07d8837023a15e4013800118422d245af8011000a26fc0d7811515022b041aa80931266291c5198c951a4a046c05486a7148a025c41b811d0af200240e2861703422a5c29380a102562f7c0158031134616bc0a3809f134e02040894009800220f41b2889919de0d541ab80111582001454081af022a291c69289bf023602a43538b5f1692291404b8837023a00241fb80e1008201543ad80ed069e016c45781e88013000439f883d00060d94610889919de2d245af8011000a26fc0d7811515022b041aa80931266291c5198c951a4a046c05486a7148a025c41b811d173e34b407a80150002004400289bf035e04545408ac106aa024c5af883d148e349408d80a90d4e2d245228b9f1a5a24cc5198c95015604742bc81711a922dc404f8009134e045c5ef85af0142004c2934009800200440028a81035e04545238d25137e046c5608097173e0d540498b5f107a02a43538b49148a34b407a8933015605c46a48b71013e0d94610863b113233bc1a8834d106e044c4578c0b001220f40d68bdf01010026397825904f200240fd80010022000c0d78115107a02ac0b8873f1132))) (q (ReplayFast.packedGroup 4 0x1408e81af00ea0cac0bb88370c7a11942e5800a801b149c5c3808b17be028403281a1009e053c11d4007800200440d7811d107a001c110801b002a00a4002807504462f7c5608a81022a291c69289bf023602a43538b5f1692291404b82470af2005c2508a97015e28cc0348bb5021224cc64a83e5003216bc4d3801f0019005e0008011035e047441e82210036089c002815302be0cac035873d066a015a00ac001107e1cfc5cf8011035e047441e80070442006c1118bdf04522d240028a81022a291c69289bf02362b0404b8b5f01521a9c2bc87250ab60ecc0978a33012601ac64a80cf0ba20cac055817102a6352402385270b5e027c08b878d001b2714089400b80920722003c001002200144df81af022a2a04560800f0126001c006800b00022ed45af87250022001454081af022a291c69289bf02362b0404b80a90d4e2d24522806d12663084055883d106e04746188b4b13d61c1c045853f17be026c0508b71034201045cf4013800220f4008811d035e067402281a2801f000441e8011023a040c048800f05b5003600b883c801700040038005035e047441f83f700063084000883f176a2d245af8011000a26fc0d7811515022b0403a811d0942024c05583251a9200e46188a471a4a046c05486a7012e01f45ef80a10041) (q (ReplayFast.packedGroup 3 0x20fc00485270c2e00f40008011000a2a0456089bf035e0454523883d000e08540078a33192a15e4004852706a6004c087811d0d6a252400e82eb00d6006c0a9832a8013000441e800716be00445608005150206bc08a89bf042a003c0498003173e02d40008003107e00440028a81035e04545238d25137e046c5608097173e20f4003825516be02a43538215001e024c6568c9301ea0f8c61880ab184220dc00440038002004400383530026043c0868b5f1582001454081af022a291c69289bf023602a4353883d042a003c0498cad146632541f18c311842095404b811d0af201d41fb80ff0656000c006800100b6) (ReplayFast.packedGroup 1 0x1c6b910820ba4350883f0d721af447b4001800200445608579000a06bc5408115148e20dc4df883d000e085400783531466004c64a853d0006))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 47, ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x490088460000000a0000000000004000820004000000860000040000000, 0x490088460000000a00000000000040008200040000008a0000040000000, 0x8880000000000000000000004000820000000000820000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x490088460000000a0000000000004000820004000000860000040000000, 0x490088460000000a00000000000040008200040000008a0000040000000, 0x8880000000000000000000004000820000000000820000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact hg 47
  · exact hg 0
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode0 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x490088460000000a0000000000004000820004000000860000040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x490088460000000a0000000000004000820004000000860000040000000 (by simp)
  refine peel_all [30, 53, 54, 59, 86, 101, 107, 122, 173, 175, 205, 206, 210, 215, 219, 228, 231, 234] 0x490088460000000a0000000000004000820004000000860000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j16.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x490088460000000a00000000000040008200040000008a0000040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x490088460000000a00000000000040008200040000008a0000040000000 (by simp)
  refine peel_all [30, 53, 55, 59, 86, 101, 107, 122, 173, 175, 205, 206, 210, 215, 219, 228, 231, 234] 0x490088460000000a00000000000040008200040000008a0000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j16.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8880000000000000000000004000820000000000820000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8880000000000000000000004000820000000000820000000000000 (by simp)
  refine peel_all [53, 59, 101, 107, 122, 211, 215, 219] 0x8880000000000000000000004000820000000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

private theorem collectiveNode3 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1
  · exact collectiveNode1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode0 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveNode2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode3 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
