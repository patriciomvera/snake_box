import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1762ac4d83b)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x17627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x1021f43a86d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0xfa1b43584d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1bc33827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623c45883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc56831) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc69873)) (.fork (leaf 0x15229c52889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba15426845)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f851) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0x20220430841) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2cc53897) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x19631461883)) (.fork (leaf 0x1d21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762b45588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b634c6585b)) (.fork (leaf 0x1b22e44c889) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ba2844e89b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2022043f841) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2c45782f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0x13625449883) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722dc59897) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17e2844f897) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e635469893)) (.fork (leaf 0x19a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d42a835) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d22c454889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63746d89b)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2844e81d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c48851)) (.fork (leaf 0x15224444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61dc39863) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2d44c895) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x720dc1a833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a472869)) (.fork (leaf 0x1822844f89d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a895)) (.fork (leaf 0x19e27c4788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc59833) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c688cf)) (.fork (leaf 0x106a0b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x112a23)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844e891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2d44a835) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d2394718c5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x7)) (.fork (leaf 0x1822c457891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba344668c5)) (.fork (leaf 0xf21d439835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622a452889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744a81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c234467891)) (.fork (leaf 0x14624c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc5782f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e334658c3)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c632c61883)) (.fork (leaf 0xde1b43582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62d459893) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1dc33837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2ac4582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x2022043c861) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x104147) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x16629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a625c49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x73066)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1722644a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d454839) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc5789f)) (.fork (leaf 0xd219c31827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846e8a1)) (.fork (leaf 0x17a2744a81d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234466891)) (.fork (leaf 0x1922a444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023f470881)) (.fork (leaf 0x1622bc568a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1121cb)) (.fork (leaf 0x1e61cc29833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23646b899)) (.fork (leaf 0x16e2644b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239464869)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021e434859) (leaf 0x12781e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1762744d81b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17a2d4568a5)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021f43683d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1111c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x120810))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422744c821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1541a815)) (.fork (leaf 0x17a2e45a835) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee19c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e639471863)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae35469893)) (.fork (leaf 0x19626c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3346584d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e638c698b3)) (.fork (leaf 0x1722a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2844e895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344678c9)) (.fork (leaf 0x14622c41803) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d236464889)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2cc53837) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19631c61883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e634c49853)) (.fork (leaf 0x15e2444788b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459833) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de344678cb)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12681c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13e2744d893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17a2744d895) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2022043e861) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c45782f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c629451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee35c63897)) (.fork (leaf 0x1a625449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722dc59837) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21a433849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17e2844f81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x6a054)) (.fork (leaf 0x1e22c456891) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba3344684d)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xee1a433863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13a2544681d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e2344668c9)) (.fork (leaf 0x15226444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x107607262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1cc1a833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1aa3144a855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1322240c809)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2c45688d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x10615d) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17e2c45788f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x10316d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da394718c5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b635469893)) (.fork (leaf 0x19a2444688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4f01e)) (.fork (leaf 0x1622bc48831) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22a452889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619c31843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422744681d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e234467891)) (.fork (leaf 0x18628c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c436869) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235c6a859)) (.fork (leaf 0x16a2744c895) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1622b41882d)) (.fork (leaf 0x16e29c4b837) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a324628c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4e899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c6388f)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1da2b45588d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13e2744d81b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c237c6789f)) (.fork (leaf 0x13a26c4681d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344678cd)) (.fork (leaf 0x20220438861) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c4688b1)) (.fork (leaf 0x1662ac51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a626c49883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2dc59897) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c69893)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x79072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e2b45582b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1722844c889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d44c839) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1a433847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ba2744681d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233448851)) (.fork (leaf 0x13623445883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc56891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da334658c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21b43584d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16224447889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2d459835) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x102a03) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x17e2dc578a7)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021f43685d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde19c23827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e6394718a3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19623c45883) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578a9) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622a453889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b235464859)) (.fork (leaf 0x16e27c4b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a899) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744a88d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344678c9)) (.fork (leaf 0x12622c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d234464889)) (.fork (leaf 0xde19c2782f) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16a2644a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c69893)) (.fork (leaf 0x13e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762bc558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f636c6985b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2022043e871) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622bc4782f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3584f) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16629451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625449883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6604c)) (.fork (leaf 0x1822c456891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d42a835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22e454889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63746d85b)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4c839) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c2344668c9)) (.fork (leaf 0x19224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3646a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2c45682d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021fc3785f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622bc5382f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da3945686d)) (.fork (leaf 0x14227448821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be3646b897)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2944a835) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d2394718a5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15a2444688b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x87)) (.fork (leaf 0x1e22c457891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1d439835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x133836))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61ac33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c234467851)) (.fork (leaf 0x18624c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021c437851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44a893) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac3182b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0x19e27c4888f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de344678c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678cd)) (.fork (leaf 0x2022043c841) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c629c51883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16626c49883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc53837) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7506a)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6585b)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xee1bc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234466891)) (.fork (leaf 0x11e23445883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023e470881)) (.fork (leaf 0x1822c4578ad) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2644b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1722d41c835)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x14227c4c821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x14224447889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12789e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1da394568a5)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1c23746689d)) (.fork (leaf 0x17627c4d81b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e324638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c69897)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722d452835) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0x1962ac45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x85)) (.fork (leaf 0x1622bc54831) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e638c59873)) (.fork (leaf 0x1d22a453889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a839) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2844e895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c64851)) (.fork (leaf 0x18622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10416f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c631c61883)) (.fork (leaf 0x104169) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc5582b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2022043e841) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4778e9)) (.fork (leaf 0x15629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x101153) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x72064)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108175) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6985b)) (.fork (leaf 0x1422644a889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219c31847) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ba2f44e895) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233464851)) (.fork (leaf 0x19226444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0x1e61cc31833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13e2644b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23a472869)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x15222414809)) (.fork (leaf 0x1e62dc59833) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de33c658c7)) (.fork (leaf 0x1021e43a859) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762cc5583b) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1422744d895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1de2fc588af) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae31c61847)) (.fork (leaf 0x10616d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c63897)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722dc598a7) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea394718a5)) (.fork (leaf 0x14227c4d897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e6354698c3)) (.fork (leaf 0x15a2744688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x1822c4568a9) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3446684d)) (.fork (leaf 0x1ea1d439835) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722c454889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13225c4a889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619c31823) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234467851)) (.fork (leaf 0x13224444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc53837) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4e891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235462895)) (.fork (leaf 0x15e27c4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6384f)) (.fork (leaf 0x104177) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1762744d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2744d81d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0x20220438841) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c62cc51883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc59837) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2744680d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33847) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19623445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c470881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e2bc53827) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x20230440841)) (.fork (leaf 0x1822e45b8b5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b43582d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2cc52895) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be33c6384f)) (.fork (leaf 0x104a07) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x102145) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1622bc568ab)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2da2191cb5d15a230845664321923e24640ff431f96a6156448f88dc8637269c18d431d862a25f418dc9ab03fd046e08d811d03f90c664a0894503f50c5e5228b56862b2d544bc81bd12f90c4e1348311870e0e0c0fb430986d20dbc0fe43079fce3fda127c24f1c890c061278e4285f7093c72042f9849e38fa17ac24f1c79086610c8d5c85d708646ad42e784323562172c2191aad0b8e10c8d54843f087c6a742e1843e353216fc21f1a950b6e10f8d4885b3087c6a34227844e34c216bc2271a5d0b461138d2c857f089c69542bb844e34a215ac00b1a410a8e1268cca851f09346644289849a331a143c24d19890a160748ca8847b08f464c4283847a325a11fc23f1915094611f8c88844331ec128822118d909fe1288c6884fb2d1417c427b91022d5a135cae50b661e32134c3eb07b1099e39a8be30e65096633e867f16d1095e10185ab129a167a12ac1111699093e71c80011c75092e3df87c10f861f140ff893912762da2016cb53069600b41a942338dfe2f6437e422f9942328c04bc5b5012e2d52113cd25040a349a10fcd431a8a1afa10ecd33173e34d210dcd5f0dba358210ccd510416354a069c5f901a62d42078cd111a1e2e6467240ef99f203bc67d400b8016342c67c8cfb01f2002c114824d1a1603c465d8ccb19ba002c12680e91a1603c46868cf119e6339466c8cc904aa32e207ccccf172e3342078ccfb19f232c45c48cb28017095c078824d199a08a465f824b195e08f464f80f90436087410f82270432002c7fa8ff3185d002e0058c3c843308646254227845e315210fc22718c5087610f8c728437086c64140f984663242078c24d045203a411e823f19c2338c6678cd1199632ec65e8cb1196632ac64c8c8b01f2088410e8c6b18da319c62d80f118b103e663d8c7518ee03e41274257849a08a40748cf519ee33941298cdd199632f412acca919422e0c651425399ca333c5c88cd084a3094462b820118b1094610e8c5a849f19645a6424d9982081c661422981d2092c65640e9849a093c1148221043a31f463f8c7718d631b46338c5b01d23162127c23f1919093611e8c9a8497092c11f8233191d092e11e8c9c847f32140018c86847b324c1018c948467086c1148c808437087c10d8c70843f089c10f8c60844f08bc1138c52845f08bc1198ff31fe230b2119c00b187508be10c8c488453086c1108c6e8437087c10d8c5e843f089c10f8c50844f089c1148ff11fde30aa114c00b1871089e10c8c468443086c10e8c5c8437087c10d8c4e843f087c1108fef1fda30a2110c00b186d087e10c8c44843b086c626821d043e3fac7f48c24843f002c619421d8432310210dc21b043a3fb47f58c26843b002c61a421b988608665a48c3e80172d14618400980122f5c005421780122f54005421580122f4c005421380122f44005421180122f2c005400780122efc0054005800a2de4003420b800a2ddc0034207800a2dd40034003800a2dcc003400180022dc4001420580022dbc001420380022db4001420180022dac00141ff96962d1c5b241fd96922d145b141fb968e2d2c5b041f7968a2d245af41f580162d0c00441f180162d0400441e980162cf400441df80162cdc00441dd965e002a0eccb270015075e592800a83ab2c4c00541d39622002a0e8cb0d0015073654e800a83972a6400541c7947a002a0e2c8a5000d070e45180068383228400341bf913e001a0dec89d000d06ee44d80068373226400341b7912e001a0d9c895000d06c64498006835f219c00141ab90be000a0d4c85b0015069e42c800a834b215c00541a390aa002a0d0c6d3000d066e3688006832b1b3c003418b8d9a001a0bdc6cb000d05e6364800682ef1b1c00341758d8a001a0b9c6c3000d05c6360800682df1a6c001416d8d2a000a0b5c693000505a62f0800682cf177c003415d8bba001a0acc5db000d05562ec800682a7175c00341518baa001a0a7c5d3000d05362e88006828f173c00341438b3a000a0a0c59b000504fe2c78002827b162c003413b8b12001a09cc587000d04de2c28006826b160c00341338b02001a098c57f000d04a62be8006824f15ec00341198af2001a083c547000503f62a1800281f714fc00140f18a7a000a074c53b0005039e00385390009038e00385370009038600385350009037e00385330009037600385310009036e003852f000902d6001852d000102c6001852b000102be0018529000102b60018525000102ae0018523000102a6004851b0015029e2868008814b140c00440a389e60022050c32d00090276195800481370ca40024095864e0012047c3230009022618f8004810b0c6c002408185ce000203ec2e5000101ee171800080f30b84000407785be000203ac179000901ce0bb800480e305d4002406f82e60012036c171000901ae0b7800480d305ac002406782d20012032c0b10009018e057800480c302b4002405781520012029c0a70009012e0518004809301f4000404380ea0002016c06b000900ae0338004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xc1008011169a045c20a841b08320b5416183d30bde0d945ad81d30486108418b8b570d520e940fd88a9111a0dca121c6d9103e0f4c5a985ef06ca074c12a881f0db22d4c1e985ef06ca1bec39f873b02f2074c5038a0b142610bc2168b55070a0e241218151134222340fd86a916ad09561ac8b5684870e140ff8321111624544d088a9136a0f7c5b48b1f101d07460a8836c8357045c5a6416d83fe21dc4c04101820200cc0148027006200dc0b6803516a6000c10081ab004e05b4014803516a600cc1008003006200dc0808335150e2d5a0d5c36516ba2d4c1c6833716aa05ac45588db12360f3c121829510962d442e681ab104e20bc416829303e6074435d832102aa0e3c3db41ab8b9a090c14a884b16a60e3420581d304aa2d540b588ab11b60da41ce84490d760df419085a103f625840d5833c871f2be457f8398866f102c5a985af0b520cdc43b825503fe07ec39c86d70df90da60aa836884ab102c5a985af04a904465a68b8702210de65668c0d15a50cd61218b510b9a0a545c38b4d0aea28ac16383ca84ab16a419b887703f61a8c0ff424396a60e3440f86d908ba05e45aa837902d70f6c5e383d6820300d45a98365004e00940148031006e00ac01a8b5302da09544258457005200ac0138025006200dc1008003006a05b419a8b53071a0954121884b16a21734080882f05262d740f9838e8203009c0128029006200dc015803516a605b412a810102d5115e5a685cb0aea28ac1e543919d9a3b8a1c7c457071d090e5a88b8704862d341c8829288a73cdc1088f3882d72d7419a8027004a00a40188037005600d45a9803302da09545a68b870402000c2e68b51059a0e3400681d302d60d3c1ac8b5687273f0c229416b96a60e3432185cd07b60f5c5e38b5502d60e4c0a08b010f6d119643e8b56866b009c0128029006200dc015803516a600cc0b68255071a000c10083a7169a17345c38b53066a0f5c1ed8bc716aa0e3440f86430bde210c1b2816b83a60e4c19b81fb0d7a05ac3dd445d903e102c5a9833710ee16bc2d481fb03fe1b7c0bc445786522c0450f8c150f6e0f5c1ed817512be2f1c4cd831b16a90e3e1c7895512be0f5a1dcc3b91f99114e1dc8fca887f10fc33244498d522d5a14acb51052a2ecc1aa4445903e17a4322444396a606c40d988d6888310e4423443f97be199a21ec40b16a607fc43c8b56887721fc5ab41798df605e437c437d82b20df221ac19502f61bda1bec37d03fd0ea61d48773065105b60b681030b9628c40148027086a21442ba83ca887328d42ba83ca886b28c408185cb07ee2d4414a8bb306a910ce2f2859e8863066c0c586f6885f28544fe83d8883b0cd41d38a1507b105b60b68b5c86fb2d4c1be81c111ad0de62fb88ab0c8a236c0a98320867f222c4cf416d806600a40138037169a173407f8035040205b45a9800306ca10bc1bc8b5106aa2ecc14a416d969a173407f8029004e05b42188a2d006600d45a98031006e009c0018201001a207c19a833f0db210641b281d30df610741ac8b5688630d545d9829482db00c401b803516a600cc5a88335082a207c006833f145a009c10086d906ca074c37d84310e7e05e439d8b510db2207c0018019140e282c50a8a1316aa0f641c2816d0712267458f840907a910c61ac8b5686f32d4c51683650816000c40f86d903a61bec0bc837d06f2222c0ff85a106b22d5a1bec15906f910be5168b530c6e10642168b5106aa2ecc14a442d93fa1b6420e86fa884b1cec39f8b6888432a54237441f922a2f8c489441d8e7e1cec5038a0b142a284c5aa83d9070a0e241ea899d13722da458f8841081b2a4c59a440b96a6236460b88d6881326e45b443b99f8e08547e4438f96020e3c4ce832b07710f2e1e58b4c87530e9458083a882e305c40b986f687ff1af41d243fb892e2d621fbcb4d0aea0f221efc77b0ef207ea1d2c95d07490f5639f8739070a0cac0ff43d39016303440843cf96a6247454088da879b25541948b0106561edc0ba81fe8797197c5f8866087932d3441f85e90cbd07461ce87b103a22bfc5b443b987560ca43db8175076305a40ff43ab8eea1dcc0fd43a98f62265c3ba8773111a07ea1d3c81f0bd2190a19eca1f133d09561c68255103e0cf21d2c95b03f50da65a988db06d2074a1cec7bb18161eca1cdc15d02f607fa1c9cb530c82074c0ae817b06420e4a1ccc91b123a2da21c9c1ff10ee235a19bc33716a509565a8829504aa0e46417864317e219021c7c88d132d0e3650a89fd07b50c9e5a8882f064d0e2e0b381fe83a71be45ff86f682db2d745038a13070a0e2c446888b03f607fc3bc816d1012203c5688ac90c2221044c28b6903a6178a1c5c99712b607ec3bc880f0e1e1c341b5438595ee2bf45b4437d837a07fa1bcc99f183e26621b9c87310d50db60e281fe86d7243460b890a866b207c19a436982f60c821b2ca8716ad0d8e43e8adf14c50d7614a8b5086b72fec1ac431d863a2d521accb530d5207ec454835790e623621aac29116a10d3e4b187750be2167a1a3c76f16b90d1635a8b5685372d44164829a86871dbc194433f92ba17bc3bd859e867b0cd412a83db0bd228543214337915221c446c433593fa17dc321432d83fe0c8444589128657265c0db899c86532c043d8432783c60a6a192c8251056)) (q (ReplayFast.packedGroup 6 0x8a65a882ab06b1089e20a8417169a087e2e4865e843b061c1ac421996a604cc09d88d681df0f044d68b5481db112c5ac40e984021522005c21d098e086410f823d1a82089c1478285001603a4114824d1a42343c6918ccf04a603b46688d110c1e328a076cca9197a03bc6688ccf1a22343c6588cb301da193c5a640ef999632e46648cdf19e203bc6834285850a336415a80f119d90a3e15a80f1051e33c4684800b1a45131e10d8d6a843b35f46bd84c7043a35b2263c23d1a7a0b8417582d7843635a211ec2d7098e0a24684823d051e33ca263cd1f0512340c67c8cfb1a3a34445cd8d0e851308f46778ced04a608fe1108cd4847b08841428cda84430a2426384c9047a08fc2628220899308bc65344c7896e32da262cc750aee31da261ce2b000e38b2260ce65000a399a20dc4c1169a3cac20d8f2c89833cac5188f2c897f2d5c7c68a8b1f1d12f65ab8fb908823eda25dcfd7042e3f62151cfdf00123f82147c28519be0a8c25b822919750a1614784bb045e0a1225dc4b7197112e672b88911cb109e66f082791bc512de65885cd196512d66878d110d161a140ff44b3811601fa258cb530ab627f420544af83fe081c0fe44ad90f62602255c5550e0106e65ab81b903622982253cb5311b623842ac81b103fd128e49184a2894b16b43c644a3925207fa250c5e70a9e152224ec9510b52167a246c5e50bce07ea1bfc37f12422d4a22ccf7108b23dca244c72f02e604f609e81fe88db2d340a881670cc105ce39581730e5d119e1c0837703f911765ad849708f1115e2208b56889320fc32f444195c62d7221ecb4d0cc6053421cc66f03fd10d6068841507b5079e0f281e703ed10c606883da885b11f42408b66883b046c0fe804101d50a465a881f9032e0b0c148440d89a2098c118437596a611f41ba835287ff079c03f43f781762d3205fc0bf018607da1d4c47f09062d9a1d3cb5510fa27cc4a58adf071d0e765aa897d182625fa0a6cb4d0cc6053432f430986120d321c7c97916a90dae5318b5683a326840e88996868709840fe41c79386271c0ff41a98352071c5b44117822e07fc002811a866f1a343478b68820316a432140378eaa1d4c5b44035915e07ea015cb51103e00aa019c7cd0f922da2018c9bd136e07fa015cb510db217a441f83d280531f445b4402796ba009c012802b020200a408a8031006a2d4c1c68033006e000c100800d108e0d942ba840b16ae21e4439887d07562d540b58a250bd60cdc0ff836b0d5e07ec0e985c30686189433543378cda0cdc32443738642236a1a1c5e50b86167c1a7896507ad0cf66cb8dac84cb37841328de2862f26845f6899a822b04545a6402980522d72149cb510db22042121c98116a905ee24c82d482e326845f7899e80530c5c121803516a600cc01b8029004e05c442385c9067905c61008243004e00a401b8033006a2d4c18b802b004a04045a6811710960cf42e3836506d607ec4468243062e1aec5808027005200dc019803516a600ac0128101169a045c425833d06ca0a4c39c801b02e21e4436a86af16ad05c61008243062e1aec5808027005200dc019803516a600ac0128101169a045c425833d0b8e0d945168739002205c43dc8827105a05ec3e686fd0dae07ec1d288a906862a445498b690732281c46d4343882a2d4c4548365122a0d0c205887316ad0dae39c86d70d461bf21a1c8c910d629045ab42938862068440f882f0f722d443bb8292867b2c0435d87b10f660d0c3bb817b16a20a4c417836503a50c5e12183170402000c51888470b920cf218bc03516a60d9412180330056009c012803702020804001803516a60c5c5a681171096003c516833d0b82171c0ff83211116105420f88a9075607ec36b86bd06d6099c37786a114862d5a1b5c84b16a628b419e85c1064207fc4458415083e22a42e381fb03a61aa45ab43698b420d3a1acc29316a10cf61ac83ff07510c5e5a6811710960cf45a8881f0db2074c37d83d30e2a1c2c38985ef0686106c2e0831686b32c04195899d132e07fc446816907561eda19ecb4d0592045a0b8c171086a1ee2193c6df0d521a8216ac46f16b50b1e0a381530cc909567d082131f45090e013802900660dcc0808035005600dc012820104862d4c0018255058e2d4c1b286d903a605e437d873b0e7e2d4c2ba8a31107e17a419b81ff11160cf4549843d140e284c217838516d2257c1b442c786ca074c16386af16ad0b1e5188b510aea0dac21e86170c4e0a5416182c70cc509565a98b4d04aa045c16a8b510db20f4c2f7861706ca074c1ac8b56848700a4013824316a20e3c4178335064d0e3e0138025005604041218b5104aa00cc01a8b53006e000c100836503a60e3c16182c7087216fc2e28b570d5e1aa40ff832103f621e445488dc871f00a4013824305290dce40f882f064e0cd45a8436b828e1104085829486d326d44d0433d8aea28c441f85e9066e07fc445831706d604fc20a83f6866f051c0a9866a866b2edc149431783fe0c84445891711522d5c35481fa84ab2d341618116848700cc01a8b53006200dc0018027103e1b641218a31074e107441f85e9140e282c509864b16aa19c4336838906ca05e437d81ff0e7e222c1c289a1136a2da40048b1f0819090e01b803516a600cc36c881f005200ac01380250202) (q (ReplayFast.packedGroup 6 0xe042c18dfe87030ddc2c08de886ef0b642bf8dd285b30b642be8dbc85c71cec39e83d485b30b642bd8dae85b30b641718d9885b3086c16c8d8484370aec10d8d72805f080402d802e83c30e04493893106ee12ba0edc74703b60782219c95d0b4e080c3b485c508650da610185b906d10c9e1028a430ef20c9a182c4a906090c0e278830285ff13fc27742e189fa0bfa110c22105c109461108cff04a212fc68b42bb84420aec25d8d0084ab095425e458b84aa162a262c4c50b15175e7b68f7e8bab3dbc7be45d39eda3df22e8cf4d1eb9173e7a68f5a8b973c6c18045b59dee3c322d6cef91e15169677b8f0a8b473b34772459f9d4a3aea2cecea71d75166e7538ebc8b330b9c748424f9c12093a2cbce0b049d16566ef8df28b2737746f945919bbe37d22c7cdb51b8d002e0058da485d7002c6d142e199fe0aea110c2e10442335a170ccd319d50a8e7e782a285af3f3c7ea40bd817a363213fc0bd1b15002e05e800b1b1d08f613f8d74817b163c16b82eb05c202f411e8d3e8b1f09fc6bc458d84fe35da151cfd305450ee67e283b8897b3ed425e458b9f6612f2270cfb109c116267d784e084ab3e2c12a44c59f12095225bcf850989114e7c184b686033ca418042fb9e4e0bea20dcf2508a6106c798445388a63cf22c3ce97098712e474142e79caa0b9a172ce5305c90b7e72882de8983393416d44b985ea130c2608e4b0972396a260c4c11cd1130e7398e74849f386c12742bf9c320afa143ce17050d126e709828285eb161417a84c31c22126c71044c3898638ba2c2cdfb0b0737942c0cdcf0aff36e42becdab0af73654171cd8105b3086c6b742bb9a2a094210dc4bf04360b8c16c8d371a260aea10dc21b1ac512fe67e84bb99a6339a117cc67045d0c1e632822e85470c1c15184bb1fb90a8e1518fe4860f0c1c25f84bb1fb512fe1518fe284ab09547cf84bf1f29095612a8fa8898b13147ce84bf1f25131612a8fa6896f12dc7cd84bf1f2112de12a8fa486030c0420d8f348603114c7a042fb85f6106c79942fb88a63cfa17cc2f908363cba17cc4531e750b9e17382f90972398a17cc4c11ce10b9e7398e7c85cb0b9417384b91cc10b9e2608e6e85cb39cc73d42df85be0b9425c8e5e85cb130473642df9ce639e216dc2db05be12e472e42df898239aa16dce731ced093e12782db093638a216dc4c31c6d0afe18082bf0936389a15fc4c31c690a1e17d828709363892143c4c31c650a0e17c82830936388a141c4c31c6109fe13f82e7017a34ec16f427f8436359a128c25105ca0b6c15f8d3884a3086c6b2422f850e12dc117828304a209fc262442b88562d622bccf97059a3e621ffca430d561d9c29241178b922d342e685c1022d057e101809f07fd0516102818d02be05122b1cb51030e08a226cc3ef09b115861f78b5515be13622a4c2030b4a167a255c73d09551276101849c83f303440fc82c3032e0a72250c201094104062f781008a0f080c219434f84060d3a237c46f16b50a5e3228be70c95085e5a8835917520a5a08ac3f1042e1204283411182220452163c2c716990f4e1e98b508167081c0594447888e2d622a3c00710b90ebe1d78b548a8b0004435454384262a7a2a0ca6516ad14fe00288a68a7b085c283453b90122d4229cc2070bc514de4bd8b5485d30004174453592fa2d52299c0030b1914c61088a3e8a5f23845a9452d91be2d4a295c20502890eb61d68b5487670ecc5aa43b7876e2d52211c21108450ed61da8b548a53082c36a407f840601fa1a5c34b16a5149e100802e865f0014197445188a22d62227c44f16b111362268b5888ef11dc5ad447188e22d6a23ac47516b511ce2398b5a8a4b081435042dd800e0b721a9c35316a50d461a88b528a4711e45ad452194ce2d5a28fca6916ad147646b8b528a3729ac5ab451991b22d4a28bc8dd16a514565668b5c8a272b445ae451195922d72287c80f16a114365308b568a172b4c5ae4509959e2d72282cacb16b9043e0878b4c821b04345a64503852e2d4214cc29916a114063328b4c89f7080c2cf44f98cd22d3227bc65f1699137e3338b4c88b719845a6445590222d42220c66316990b464058b508513201c5a840098012143a11fc45508b62d9a07ccb57150e11041b54047808e15845a940bd85a202f468c80f11a1e344468d8675169a33ec67f8ce9047e333c0698cd0817b137c1448cfb19f203e41448cf909be02f411f8ceb19a60a1c25b822f05060944262827f18ca2df463340f999ca33a407c823e817b333c05e8cd089eb078c161829c80633bec0188efc89e7033c06581f687f30fe44f983da888b156c22244e79b221d046c9436386c62d5a089c1131699139610088ad0ae61522271c9bf138a2da2262c4c518f10a261448d02897b12f47de44e1897a3eea26fc2891a0908be1178ca4896f12dc65a44db91b62d4a259c0d503de12ca26ccb5507e60fe45a984cf90fa26021b8cea906e23aaa259c203070e12ca266cde10f8e378a265cefb135a3bf2264ca8711c10d365a9834b011e0d32263c83f0ad21cd20f0c74d03c207fc00281fc8937387c1268e1c889737bc6f08de31779105e75489211d550f061eb8b8f07c10b3624d8b58856b2d6c214849908dd0a3e4d489a516d10a162e4832884a7154c46c424d90862d44166884d1699) (ReplayFast.packedGroup 6 0x7fa2e5c0d101a611522c6cb550e9e14da2bcc5e908a9114e3be85ca85f31ac43be82f8860f0c1c229441b8efa106a24dc5790b190a0e349849a845f15e4349822f05063a7a16fc69305bd0b9634982e48b331a4c2cc427f8af209fa11ec579047902f62bc80bc85b715e4349822f05b513be11785790d2613ba16cc579045e0b621bbc579045e0dda17ac22f0af21a4c17a8ec4843708bc2bc821a87ab15e411783d4870308bc2bc83811bf90aee2bc822f057503c62bc822f01e1163e005858e898b0c1c2624255860e09522c5c3070b1512de18384b68ba31ac42e845cf8d62173a17dc77d05f50c063be8f1d06011f863588f4889d31ac47a542d38bde17cc0fd400989d2125420c82d30011058e0b1852a8fbf065c0cc81f68fbb2d3406f856908791f5625585550e7a1f523edc537181e14d23ecc94f12a207ea3ebcb4d0176044a380c7010fab2fec37d41e19d52078475547d396b6127c0c982d486df378413b8de286a32d4c1b7804106a11f465ae876f160214423e6c5c11335085e5a882a7042d1f2668886751a1d1f1e66785ed19a11efe1a286b304691eae2c1877703f50b065a8819105820a623d4c54f10521be23d3cf710ebe3dca3cccb51058602e42814795890a061c3c9c471179a11ca3c5ca1f13d911d65ad8485030211d23c4c08d04c208d23c1c3711d3a39fc7444781915222b40fd477f88c62d623bbcb5715be21d41b542eb945a287c0b5400b8af20bac3bf8d7f039e1ddc005477f84fe002a0e7c1cf1ad91ac65ad8f4308563d122bccd33068a34d2183c57916b508be117855d060d1a4e34986b116a51df679084031e3d1dde11e80bc8d832d4405c82c90d811d9e301856f0a3d1d9624b84468ec3031c3404185830a1402028c051004e149a3afca7b14f207fa3acc87306d51d462ff860303f519ce0e8850c837b016c28041b1837a06c44d041b3838206cc4d045018072149a094c1290272116a27bc501024e13da338c6710ce62da23a7cbe704851cd65a681ff0ad610f2027c027009e149a283c5c30a0d1cb65a881910e530b2414a472795122d5a391ca870d66074a0ddc4db03761462390c30f05d1100e3908a1508062d4a390ca1116a91c7e01e852687972d342e483ca8e3b05d439646778cf219dc5b4471b96a20aac0c3835c8e1f1ce435d87348a2f2d4c190851703fd1c3639c86bb04cd1c2e5a9832103fe21e429747078aa6160a348cb5105821a42382c73903fd1a3e4cb868f134205440ff46f5960217244cb42519bc21f3c6f142219dde3c0a078c22101e20942379c3210cb91bc67448e9c8ddf1ab4376c82904d51bae7b88a7b1ee5073e6c881cf1b251ba6412828e81db2d640768bc3089d1b9e4d585bf13390bf67a98f6484f72d5413d8b4505f91b566c8874d1b251b4e6db8dbe8da337843e98de2838f3bec0e38efc82ab05a40aa85348d9f1edc0ba87b08d9b090c0ac838e8d970a3c4d046c985720d72363c1ed03de07da362c90f182a2442361c56b121d1b065a882ab02fa0d7235aced31db51ac6723843b1c9113ae2758b588d4f17044ce81690f6d1a8e4d08151132d1a8658085c9050a05d43db46998f7e1a6234fc1a303b22da234ec52503f51a6e0ff831b1116268a34cc7c516d11a5e7798f068d2b10545a646939c8e0bcc724469183220d5208cc1330232116a347c88b1342070448a46838d060c6c4ce468d864207fc44589148d072fbc2e086528d030fbc1ec451790f2145a09ac6f9026a1bfa18fca87063d19fe5fc86fa8cfb17245a6467b882a0f02334c0ef03f9199e35986f68ccb1f0c0ff46638d7e111a330c6d70db607ea32fcdbf1ba9176e2ed8b5a8cbb136c60785168cb716ac27d465996b61264315438b969a17244ce832b0716140232bc55303f519563e185c10f6d19465a68a2b0ca1194e18d81ff11162682328cb4d0b9215d427b464f8b4e13ea1eec0c707de0f72324c36b0316146a320cb5106aa2e94281454d8a9a03a22d8c6bb0f821ee209bc519026e14ba0b6cb55063a0c6c2d8816c8c7f2d3433685bf0a0118de5aa887d15e60e3a314c62916b518b65a9855b150e14621cdc66f073518ae5ad819105a918a60c8849f05a9189e40f8610827704ec09b86448c4b20641494623818203140fb461b9032178c40942f384f60bcc5aa434b96a61214022834a8b7b1ee43db86bb0b7a0c8230bc8190c231b64409417b830205ea2c0c3210f9a1602307c55101d1183637286e303f5182e0c181f68bf721bc44385448bf32a4439f872e8bcf0b0414e45e59216243c0d984888bc71b8436f81fa8a3f154c074402d951600b20dfc51f037e0daa2f0c8730a8916de15380c703c60a722a4c5b70a91177e2158b5715c214122eec0c50b0d176e2388bab0a45176641a881707a516e617782e88b0f00ec0c985268b0b17f427d4407880e28345aa45839482290c0fd458187321f24190457f948222342a2457d9ea23d8a17ccf471e460be22bdceff1e2113fe76b8ef089fb3b5c77544f19d5e3b12277c2831d31130e7428e9889833a1474f449b8936130225fcde71bf912f66f38e0285b30b646e844bb9b76374225ccdbb1bad12be6b88d888437086c6c144a99ae2360a17ac2db0b0e3ac216dc28309863a6a141c4a905060b6c17a8e4e895312e4743428387aa0a0c2c28e1487ab)))) (q (q (ReplayFast.packedGroup 6 0x14de04b80930a6d25be18d8989132213da4b5c03d0aba1c024b4c34506d5259e20783e907b525962b985f50c1d119e75484671d55258e1438deb1c011ac675486b11d5525865aa85b312c10a1e2e882868507174414142bf8ba20afa2cbc5d10b2d093e2e8824e85b7174416d44ef8ba213ba17ac5d105e925865aa8ae5071d19c656b867092b310045aa4957819e0164293494f81a217b4328494d944a17921ffc6bd07fd25265ae8ae5128614524a0cb5d1646255428846d39bde112c26686d285bb0d7419a82dc927b2d743b78b1f15fe14220acc15912de25ac09b446188c21dfc0fe442b88562d6a433c56d10cd1a465ad8485030e11c2160cb5105822e3434849399116269c0b849378aea20fc0b946159d5224c475545418efe15020cdc13503361bfa309c6150c261c02328c651108e2d32393c97112de1432243c4870e4e2d4a0a3c9ab028e2672497c24d109924ae37386529043205c4108b6891cf15b439e872e8913239c244481190222d5230bcb230ec6185a2a0c4610a81249639e854b0e01248e27484a891af02e45a6481190220c72407cb55134e235a3b2c76516b11da605680af0dae1aa435e891084c72d640b2880e84bb098c12e8b6684af1da412b46ad8d5a1f0439c852892332d744af85108ba3383c4178e0c817b174405e89171b0d02f605e8d9e922f36446c98baf1afd244e2f9860e9223160c34e4909854a03440c384f483cb031c0b5416383ca10a40b149078b92213a1dac24d052a20f2044c08501120ed2185c30b05d106f60c481bc91ff17f430081fa91eb16a427d48f1932e306c4cc406193ce0f6202bca2d14560f5c0688b4c8097015c030804b016523ae0c8829c91d32d4406382ab066b2d4419a835c87eb0fd45a948e1882a05aa46fc4cb1e0510264d8840891bb1ce435786fe91b7288c46cca2d07b5235e43d858c91ab2d4415380c706b1234e5a988730c592326213842910d90f2e5a68a2b0795231e5a880d10e591a4e6f082731bc50ede5aa83b5170a0eda322c4d30a7916565a8835917260a622c8c5950b2237846f18dd9177a372a321cb5715c20daa0a9c64502a6190a2e7cb5d0a0a302c28544e9969a33e43e380f088a7114c2744301860213a216fc3010b9d0a1e14382de84ff09fc6cf45d1817a3682274c4e90ba10b9e2748f5885cb0b9434982e71d2523161728e8e91870b9474642fb9e320bea436c0d510d917b606985ed1699182606986091699181e0698607169923065a882a70d8e140a45dc42916b11eae3d58b568bcf0a9c06381910bcd2276505889c8fc712143f1457996a220fc2bc47678db61d9a3eec0dd0fb906f605b81bc8f2b1e545ad417b82f62d6a312c62516a115fe4ad857e8bb317645a84479859a11e2264c4c916a5135622b84d482ff01640bf44a18ade1282358c92708ce24c435848238aa6208a418cf711ee6116441847db8fb62d520c2c0c30309197632e8b5284fb0bcc13e42f785e62d1417b44af893612ba45cc5a9069f171c1a748b796021422453c427114b10a40fb48a3885210ac21381f716ae2d741008adf0756145244ec5b3113922862ab852c913f2b7c5ae489d90fa2bcc4c1489b8b06145244cc5f7112f20ec3b78626912b109c5ac48938aaa07fa447c4270e41221e78b82fa910b15d4395488385520a7c5b348819076179243fc94316022672436c0d703ed21ae4a18b5c90d3031c07548678e7a1cc2432c2a70461218e20a83e290c3035403f47e1819203340fb43c790fa18b21bfc4530b9d0dee7408e8882ff02dc0bf850083570dec1bf8b6682270f1c2658b5480a72d340898b7f0355012e02580530461106e78180658fc23c4c20d406394e23dca030c06100ca08c202bc05700c608c2382c73d0e09217e24c8b588ed71db43b581fa8337066c0ff43c79df60f1c77e41259a22343c09287c916990dfe754837f1d550dee7558ea906f6217620b8b528af73aa45e28eaa85f315ec17c485b96a21b6441d850e806b22c401a4859944a15d4487485796a20a245f9850e8f6b1edc5fe87b48c9f1d6c2e3864e90ab17c42d3875b1089214e2ad882f0df10d0e6e584cd1baa37aa12fc25f068521465ab86af06d51cce39c86bb0e65213e27b86cf071521362e387750651212e4a9895703f521164ab88438b8e13ea05fc199001a00ec05f444b9be2112c6e58dd4881b078c206443f887e2d3205fc1f7017e149a420c5730db620e62a780e8906b094436881fe9063117c5b348238db61392250c6db09410ec636787b70762266a40ec4e91ead205604983a6902316bc0ff480f96b21264223444f96b21264227446188c22d62406c1b3083d043e0868b8b021d202e2e6899688770d1428642f385e610ec5a9421184222da2404c83d0f610c261848b5680ab01540884807903616cc32145418ebe000c0fe43098a822fec28d404180820c245a9417582ea1cc23fcc14b055e08b23fbc88f088d1fd602381d28eb32d5c0fd85830eb10b7612687b8823f047c16e43b381220eca3f7ce951d663ad420b8e8109851fb61f7838907b104de2978137038207fa3f5cb51018e1c6a3f3c72708e510e6336843880db08b4036823086a72d4c178835282af15d422041498292055c29547e396ae1acc54586f88c2f20fc30b477d86221a023a7c6010dc215c428f46b18416) (q (ReplayFast.packedGroup 6 0x105c7404a71899a12fa535c4af13f1238e43e88e294d302e438d4a679d2a105c4df41db8da20dbc0ed4a6587e60f82531c0db038d29865a98a0b0aa2102a52ac5c91339204652a8810860f0c44183474b86361d2c1474a5590ee1632529c42b0a29293e5a882a50d8e16520c5c58306d6146c0c5836c8b9f160c2e74a45906a000c3b84961941625824cdc99d182a266a096c12d1a21244e2b98912947f182c23846cd87f205b209bc6cd026e090a51ec0bb0ca128ee0aa87b88e3b037438e4a399e060bea51bc251096925365a6883f144a253251ac0bb10c528ce5a8818711d128c64628ea0945f3c1417d47458d761f043a2468d86421a342b686c48d3b183434e47bb97de1eea514c1830d91289e4848cf894431aec3dc4931890e121428d836b031604da19bcd11066e343a0a5c18302951e362b689310d890b5e3ab86650f19096e35f825a85470b5c1514a1d8b520e3a093c12703fd1d163dd8bef0b610d0e1a182868e871d0c3a28b68900f282c2a888068f9b30543e641cd839a0a3a2bcc81b0af1286e07884a8942f3a842beceb7133114c677384fc860f0fac1f042559eaa3d947bd84b704aa0b5c18382a28797128c2984393969a15d442383ca860f0e4c1838f771e9e15f250ac02703ed260e77a8f06850736dc1bb84bf13060a0a298c6890a6126de07080db102126462f789b684df37846f1827904dd076e0ed8d908a833dc42a08f7282eb36440ba8d928ed315a43974597816a1dcc3b440bf8022003c05f42e58b2e0b92127c24f05c916662cb85988773093c2cc42d787720b5a2d1c9910b4528464c88ee09333264476f427f84fe266205ec0bd13310afe70382be932b36744ca497582d625d24c5c60713151d363a68b54935b25144d649cd939a2d5213bc5f704ed246648c8b5c92cb22c44b24465890a2d4c24384650815185e30286168bcf078c2f349c7816e271a220c577049a03cc220474f915a1d3a02acb4d023a01522a6c5650a9920262e48808941f3c1c7738ef28cb7027c086415f8116057a1c0c83d09ed02662e3865a81070264041428387020a0a409c83b0eae204a25ecdeb0979275e7738eee8e3b2d3406f871c89f317c42fa81fa89730fbc18883d8887b2d3421c84f908790cf619e84b8933f294c4eb42219db6088417d48f59d6a267a360c83b10ad13a627482bb0d823392097c32110b104ae688812b1a1d04b6687812d025d1fbe47a81fa8c2b0b9c7b442a185420a722e8cea91d5618542e8457b933e15ec3f7422996a2031c1144a099d3a27d2501c2b90d8e0a72500c3210a3927fe70282be93f73dc42308f7293f3366c4ca46d58daa20d20edc1db1b2527d6759899e93e312a419e49ef9db63bba442c33d1b81138641f888489770cf425d439389c20e4a117c4c30d6208ba4f6ce8b1d3927a6759899f1db51d3656f874c93c71dc4002883493c33bbc20d42879c020a1a4edc33d1b823752041c08300fd04be0978b6687ab0f5414149d794aa090a394cb5101a21ca24eac55709b5273e41d870c939b21f456f86cc8ebf3dc43af8f7293971ce435786fc9393016405b8586938f00ec01749c581720a9c27a49c395e22bac5b4437186e239fa4e0c0a316cd26fe261822e821f043c5a64111823604424decbfd0e5d216e5a8876f10b526ee445890c86ab0b0c06883548a4b1af429249b9945a1a0a495ca2b12551f364d587cc936f1db44d649b38e7a155437d49b183e61dbc1ac82a516a10f9e20883e707b526b62e388f48b5f0c6c2d7839c931717a42fb898a934724fc3414927880627dc1ed487581ae1b1a283c5a90a0d1d3643e838e8e8f203c40841758e8e1d340ff4163832a05d20a5c14b02c51f7643a857e89d713ac2854735969a20fc39a47719bc209cc6f1471d88721f742b484f997da13e2364c14b0a55049e09381390e5d05560ca871c809b0c540aa81fe804f009c02644ef89de08ba34ac55703fd015e50f80568c97224417445d1924e07fa2c4cb5105421b22278c589072508be32584f081a71dc406985d1045d168e32585a28723192c1c844ef81a61dc427742d981a61dc416c437781a61dc41bb421b81a6086a1eac0d30ee20f521c0c0d30ee20e02078c0d301e10cf63b8833c8b1f1dc42c7400b8ee2002c6da8dc887731a541dc43938d2a0e4a4cfc64b1d9126663b88db2932b1dc46d849918c963b2a4c7c3210d892636169864e809b0134293498b969a10541eb43e187b22e541f04989882a03441eb46658f8219924c2c4f307ad1cd65a685e9145618fc39a42f596a60fcc1a542db8ee2192c06982db09e2251c17a498384ca372a3afc461040e1d7a4c0cadf01262d52137c26f16cd12f625e8286923314246118918929b05344a649478af63a5234acfbf160e3f02325cebf0c963afc4a38ec08c972d541c48ec08897376c22546478c8e2f6c32542778c0e17a434a816a84e709dc13981fc8ee3369c6d481f383e62d443b8497f818e0fcc1ec497d93c2273c121497b903a3da24bcc8b3116a07ea305c1890c1512fe25f828292ef17d445a88408c832d4416180d10c8107ae0f58c0d0581212e20a80bb07b51f1e24384728a8b07ec425854485770aec069cccf19a21f1c0698b4c8f93230c75042bb857603c43e48cfa92eb2d541ed83d7141a257c121476791621d9a4b8c48508e5) (ReplayFast.packedGroup 6 0x456269811483a3293452886f883873dcc52381c2806f00dc5ae8b5715be01244a18b5c839b0e442d2419b80061e9a0c0c4f7071505b60de81f6828b206435986fe82731c1439b40438e0a1bea01bcb5d0086257c6068b5715be00dc2158515160100de5ae8b5715be2d6401b881f0086257c606849f152e02943e982d502f60634188880f160214545218a4105a604e40a2854f0b0612742dd88dd03fd05160bc86f9063629442c6403796ba010c4af8037085630345ab8adf1602145201bcb5d093e0b540c08043014a2a5c4af8b23181a2c7c58c816d169a105405d884b028a2a9c1f98b5316ae158443e89a9134a00dc40b8821033629bc54e403793522d5c43e8036828b2d744af814483873dcc3af8a4b026900de547803683731cf437e419b96a60fe44ba828f0636156449d416d96ba18a424f8a970bd2207c41f83d2828b2d745ab8adf0a2a2c02021c04316ba30345ae842b16ae2b7c4a185151601010e5ae8c0d0c52207c4c5849f152e115416a818d1646010c5ac8721130a2d3441e413d95ca05b2088c9a9006d043e5a98a0b078e2d4a052c4870a45025654386b306c5012e12f804b03f9023e26f8bf508b50216505855b081501ce5ae8adf0b9d017e5ab8a870d52290c1b140438db2010a024cb5d0ede22da021c043011e2d744a1804908561f42024cb5716ba250c5808b5d15be207c24f850b0a1211d43148a4314820b4c1ef82d10a9e1c4438040438086023c1988b5d181a250c5ab8adf009210ac28a8b0080932d745ab8adf093e0e5c40f894305e611bc3148a8b151e012440f82f300f20bbc4c58aa30b1901260248aab107901265a6805f059e105432d404396b2023c198849f0bba01cc5ae8943008610ac1988b5715be01243e84073969a01cc02f82cf082a0ccc087809f0a4601ec452404996ba07ac28a8b008087010c5ab8b5d15be250c58085090edd010e5ae808f07e6250c24f8b2308de212c0c680430c0e188c03c83c1145a04f2021cb5d1646127c047846f031a0ab4291847d09022d5c545839715be0cc404285dd07e6250c179831307b20f6c03c8a2d08262a5413e804900860c1440f84d7151e0254359850d0c8604d455886e70222074204acb5916ba025426e8263014904f65ae86f512062a62088c1b90335029644886f4812b135409e4073969a0b3c02f8b5902ca127c05d8415021e04441b3809f00ee064c0fb81c9085201cc035844f048a051201bc9a50636156401b4085812a021419d408f96a6023c2ad8a0b06620bcc24f81c300f602945a6805f059e105432d87e70815070e5a98a0b0ab60bcc24f8a8d081502962158b5314162d742228b530ab6282c5ab8adf150e0c24428851d038610e2047c331011e0c0c24f82f716ad023e1988b5d1286127c0478b5d128602940e6842b0fa1023e5a6805f059e19ec20a808f021e01e41cf827b013e0b82181cb5d1646250c2158b5313e60bcc5ab8adf0a0a1de43bd897085ef0bcc5a989f3151a094c5ae8b2312862b7c5ac816505ee1de43bd83df006a160c2f084eb0fed094e5a988b104a50bde5ae894315be142458042ad881e259c1e080790c4507360528b5d039a1dec5808b5d16ae2b7c5a989430a161d3c2c141cd8c52207c287413d96ce09741568230814b0cc45ae81eb014a10ac5ae89431602145456f8b56814b0cc424f8a8d0c520b54291818d014a28b45ae8629093e0cc45808b5d03d62d5c56f82d503022d4c5468b1f1632250c17986e70a2a290452188ff0bb2207c505855b039a2d5c5a9881f1416156c54787010a3a110c09e41cd8e0214740e68316814b0f0403c839f0c460f6c0c08b5d163e2c640f58b010149084e1cf8680814b02945ae894316ae0bdc56f84d9060614542478a411486122c47f8213151101be037822a86772d640b2844c86632d74580876f066225042158b23093e207c2fb862b0a750cc6554833085c30b841ca4331969a2d74580876f12860cec1988b5686772d345ae8b0112861c1a198c41516ba127c56f8b590a2a10ac22e833105aa0cec03c818d09e60f6a383cb5316ba1dbc1798b5715be2a1c5ac851508562904521817b140210ac5a98b57150e1054179867b017601e41fc8a9504061c1c2054a01903e156c50582d3151e054c5004aa995522d5a555c81f0bd20f4a554cb5d0ede2c04404883d12862b7c5ac8515085629040b7865911fe207c1e9493b92761472552ca2d082a213a551c13906352a863a081c8951b121c291419383262a32138c27504e207f254fc121084511ee7c084b68273155414b81390e0100de01b86fa8663017c24f83e1082a0cec19883d706ce11ec06780cb00ee2a32031c0631ee125c65a980350c59023620983da809702340254397830225c2170c2e1072d2a76357850c953712bc27389f8953320f410f4111969a0444047c085011e0d9a545ca8b0a452a5e36e82d4952b127c3e98a8d05a9196e5a68193031a07dc279865a930b10544c24a8f96ae038407386af03361432546c18d03ed177602e85dc95131764147450f8a762fd42874a179bd60afa252c7c3094904b625f812d14e124464618a16825b09e409646b98d721a9448848078be6201a33ac67501d529ae15d8a6a950717243db4a7d8d8e23aa166c2cd16b529e675b85a294e312fc266828285b30a0c16c8a7094e7))) (q (ReplayFast.packedGroup 6 0x237a2bccb510c1a15e21c0cb4d11fe0e024c0c2f310fa0bd24b8cb5b09320e5a4accb5d12862c041bc490b8b92288c4cb45319da613fc29848f596a202e439641318262242a433c8ab0d192086215846e82a7156c0a9457b8af627d2405c95f16b91ca6009800d062209a2261c9f511ea251c26146b187e628d22a3c9590a1d141e18787de850b211c35e828483eb2d744ae84d483e32d34511821e83d31dd428341df83ea07c40f481df0e7620842a343af87de0eba03fc0cb101601fa2ddcb53150e145a29ec5bb0df90fb61c3889f16a90ac626982b107da14f2274c0bd04fe08f424d8d7f09d235b2342cb0107561442333c8e717fa219a092cd111a1e049434286b08927121c2428b571052199a199c493066504765a8817d0e5100fe08e803f01d525862ba88470b010c162ba8304929b2c04541417b885605ea4a2c2c909e50d361f9884a853705f414d404596a6011424283f306990cd60c3833488e7182c239493b9afe139c3bc4679882627fa29cc6790a7124763698dd9138a372a40aca8708150e8e248849516cd08b61d183a104591f1e3e38b5a8fef1afc41d872a8c8b191428d459d8a9e1c022cdc59b0b3a251c750415782ae2d32254c2bb095116062e48305945619aa014c91d12360c1401485808e171c2c5a9425196a60944368870b8642275438544c98fee132218bc317123e155c3fb47799b0e27e22e7c0f10bd633ea057c0ad015e02d43bc85ce8c230b343fc443f92be25544c4415d907618420a7c14f02ba10fa04bc097102924de0c380d11361222616684990db21cba15bc2b7058a2d9a121cb55127e090a437ca1f111a265a2a2c88910de151249acdd91bdd24ce5378a7516d1245609589e28d5b1aec35649139d2a105c504421f969a211c10f41398db204e221dc43b16ad239646488bc8c9b16cc326452188ae26041d7443b868a10ec6118520917f16a401a41318262245245ecb5b092e0b5245bc5c914460caa458c83d0b921b3a35ac4cb0d692296357839e91432d7459189550bbd21de41f871c90a315d44a648098ede202237cc55b0df11436543850c902320643914127926e049a400c1fb0f021ada3fcc6dd05a91fde60884da8b77300437b4405880a16ea3f8cb4d14561b023f6cb4d0c0a28940a647e7969a15d42364085810a2d4a3e9c6c711a91f362ad87228ef70c441f5877a8f971cf42b287308f77250c3f68b5488b72d342ba8a2b108e172422d47b383f622342a24695911623c229fc0310006146a282c24d10760d720a1c5f3028513de0fc877c82872d743fd86070fe2200440287b3160217dc5ab84d509ee050c4af83a50b0609a435e85050a4a2d4c14287b114b2297452f8b4d0b82264c4c3832107c214fc20186948f6717a44848b4c8abf157c5ae47998b2e07ea0f5cb5d128607aa2afc58315c21412289c51316ae201426a45138a262d544a18b5c8a272d5c5ac87fb0c0e20040c3879913ca0e241348b5316ba2c044ad8513184617a416982a5169a0814164855e8a271fec4028b5d0a26256c52182d28abf0a740f7842f0a4a297452f83310816157c184452d89b63044296479996ae201426a46958d2a102a361c91f0d85159e2a5856701d11dee06888628a6314c478247378b8226ac58089430f9a21fa390c5e30df11c4641d829282d32d6c21482d482a305a40a887b28c1f22b4307427f84fe364405e823d1ada2eb46c9419d8dba0672276cb5d160213b2021c8bd10ee22fc02144f3818e13ca383cb5514162042381c29f1405026e04d8b528613064c18443c7878e2d4237fca9516b512264728488860b077c1824317862e2d4a0fec5e903f91b0654c8b4c8d732aac5a846b78dca244a2bcc57916a10e5e1cb8b5a8133251404c46a592c22d5234ec0e3136d14165ae8513183e14121bcc37916b919ee3dd87b8811f023c5a64671928a264228dc51b1df5168622b8ae113021fe217bc5a105ed19a65ad82d5174e148a08ac2a902290bee17d8f031e0a132c76984fc8cb7207c26f450f8a1e2d52125c3bd04950b461688b5c8c8b082c018464395b619c22f0c6af0465177638282668bb320bc40f85028b9f1adc352869c88a32d642288ba3089916ee24186448a77247c299451b9dfa044c3344449969a15bc300844886a71c1437e409b96aa0bc41a9809b076d03d607a80ea8a1f0bbc1d744f792ba256c35c83a486170bb418543b396aa13441e183b289e70a9c53e44d589aa2d72275c81f0db21f5226fc6d911b913665ab86b315c206fa26bcb5d1646255426ac04918461f4224fc58316b9123e3b1848b95c214520e0c2b5061100b6543802c836f06dc0e0890c86db21441b6851a88ff115c289447596b6121c238444f8dba11c2097c8ab025d11166bf8d6d09ce27c216cc2d9146e12fa21ccf0500c9092e1e2842c848b0914499824a882736fc6ed86d287eb28341fa440f815a1ae21e3c60d0d810e7e2ad8a870e050e561f78a3486c720f4350433b834e2da2199c47f08e505ee0bd8b5886632d6c213817a862f247c450430992ae07da080ca0b02010c163e58580860739fc53342f78b7613ea170ca2314a90b463b78510855b2d4415381e30f3109f651684150c7d09ee30380c707a5098e3ef89c484bf156438042458d3224d412541eb96ba2b7c0f541fd907e189a0f5c5830a09) (q (ReplayFast.packedGroup 6 0x3daa2eac81d0ba929a677a8f088b6b3bcc2da45939de63c22257c4af0b25163e2c785928b2312bc2c8400b80161642262cfab0989162e7d5858a89e33eac278491b96462d72064c0e101911d0e4d287428183004c06047118e222d423a6c91b16a50c5e18b8b5282af055c5a6440f8e9a2d521aac35516a102d605a840e94b30e0c2dc48c391862d623c9c79316b5208636e88208563120c15847838f0628fa52ac83d0bd21602526c28f0b191ebe3d787ad1335292e1c885ac9227289c4fa408f969a1724047485d96a639fc48947238ab61c8a385c8ab07c108464fe870a80c7018c42e82111061157e5ae87630abd28de2e389968b0315ac33785808af727d451b857a922339fc5a98e95082e24424c8ca810a8525464c884be92273a2448947b38f1625443d9468b9a221a2c6874a3799f628da51fce951462283251bc12507a928d67458e9d0af513be53984ee8f9f378c3e78de088cf008c0108466944f036c06e85d0943b038c07385d09423006400d8466941b15f453989de9413160c4ac49998a8629bc4cc452f8a5e2d4a261c4c31db5073e6c381ce94073b4c2be4a01802e0c1a4fcc9f50f65246e503891b09b527c62fb89f0827b2d544a1813c93e32c8c279478394621e0a4efce890ed9262e442833c8edb1db44c5464d941619324dbca870c0922a645489b689e725542794157907e055a371cd7f1026086c37144c78e7a131a462c8c51ea51eee41f8cfa8f0715f43c187ba93ab09944b141479b6e255a032c14700c9273e0cc8b5116ba2c8c4e7885a84bf2a1c46e870504be07fa4e7c199103e2d4209ec13d16a9237e4c48db70825193640d864c8a7b1c140ff85590a7914362868b5690bf1b644e7437394561bd20a9cb5302a60dca279c9fd09e514c674584c0863b0934281414791be14c2064c0db028e0c7203ac42b08de217c5ad406f80ea01ba041c0c903de020a4dbc8730afd266653681fe824f2d342ba812702ad1d36505874c8e971d2c5a8485d9ee229dc7b9446788ce21723e8cb5d12b61f424caca7912a2168a060c0c10ef9264e2738a1b0975264627384ba931715f43dd8951928e3a7202acb4d082a015248bc187054a0a7243acb5512a2287237cc82f10320d62028c19900a11b8e273888487ff2a1c37c42998dc60ffa050cb51053221d414a409d8142027215dc2bb13f2265448b84a8930f287c098495d897e139c25d4957867a258c143895384ca2142462c0650a7e3c0a14dc23d0b9e126c6b68cf919ca0abc14d41cf93f2073c07848c3884e0c3c3b2445196b2125c228489981e200ac67d474b903e0a4a3a1c9a90e861d2a437c94f0539138e2718704813b08fc04e8a9e8f9b20a43e6452f90fa27cc2974867943e219a428cdcb097520ce5ad8485147d18165a9855b13fa136a289cb4d0c0a144a078c0f113f2265448b8a1a9027173c49d47f79ada139c53541858b1e06120c7c4af0da616444c4818e8f773ae44cc47b39d7228422d1ceb90b451e2e75b8a108b3723142cd476d918a3a8a3adc8c30b350afe6f682be850f37b4143427f84fe370a3abc27f1b89002e13f800a817b02f46e146d3817a3712257c0bd00150aee15d84ae89370aec24d40f181e212ba35bc487059a148a27bc0b909ed15162a281fa88e711cc5ad46858d0a2d7233cc9790f65103e3b9840e8c9f2c8c44c433386662d6a14dc29b16a105860b087f68b87254c43744c989922d4a290cadf0a4110164aa87ba85670acc202448f891e2d720afca6916a10336065815e804f03340cc802683d325440f440af948602ba2c2c5c30eda1612312c0cf004d186e45686b681331d6c04c4127829a049a289c851169913ce455878a89d310ac32c8b58888b257432743358e821bea0c2c5910309093e1c187de83fb0aac19a41f989d237e44c38dc5049e27fc1568988831f27fc12741858cf2093a084c109017a126c0788cfb030a00ac5ae4185821202f411e861b1ad9042600581090c4a36dc41983b90b3237e40c28db710660ee46fc85990c4a2d6c2f381f8830b372c369844516b504266e18591077216646fc8df7082607f46fb8df9100a19445ae84f3018e0fcc0c7893b047a126c6b680f1030a33ec08444f3818e0fcc59183d916b6186c6b6823d12760b2427980810cb22d620fecb5d0ede07f43b7881f19f603c424d8a9b127635b40ae851316b5186e3ca8b58821304245ae8b2307b5063e01d818f12ad173e078849a888b204c4c589c9059226445ae82c913921d5c591844501e2173c67d84f3107a000442a861a932313cc4bf80810cb22d624c5ccf901e211144028650902724ec11e8d6d0f2a2d62222c819153635b436c8513102507e65ae898b1b8a112c6e08991018e1b6441d870d054e24240fc89c5088a06640788cfb0c2e15d42f4868f062625fc5168b5512be2c042c0866f0d05264667c80f116b21e5422248338c4a261c4198b5b1317179c49d898b093635b451380f08c4b36dc5a88df70772261c3ab899101e233ec41e85e90c49264624d8a9b127635b44b88b58931708f449d49899b96133449a4987801637142c846d39b8a376436948339b96002c2c98591099a36dc6e1475586ee29c2181c30316a5057e1c3815e88e7121423947538ea61d5414741df9066077a4c2ca2d13be1a3e1f983da826304c434748df89fe) (ReplayFast.packedGroup 6 0x3d3c125869705be04c40f981ef0646144456d8b1d13d6009c51c8eef1db628d445b812d0b0233ea013cf6116b23d3c0688f8103b629dc208806307c6209c01341319da6339424d8db7017a2a642098df913fe36fc6bf8d6d0952139c4ab8a3f030a29cc1c8805716aa2d445ab822f16b63b9c2da8b590f263d3c068829505720b2c125869705be11f4243824d1b9612ec580812312aa04547c08e950b2a20bc16d8131070e28d4110802685b7372c24d8db7017a2a6420989ff1b7e35fc2548957147e061453983911dce16d41f58e9507c6104408580f704de33ec68783d504aa28d427e8edb1dde29a416f8a2f03b504ee0cc87df114e000452c8a6d03f504c62738d6d1afe339425f88b7025a378c06f855519f6074c2f5839b12c1009e5ad8b590f263d3c24385971f0225dc09884211ec2229c53b80271ee61d7c2aa89b303a61c6452d884d0cf104c67c089770262279c4e989eb05b615b409d86c485b73d8453b8b0112aa25dc37587a7130e22341b441319602255450f89190a161a14459888d0b8615fc2fd86a302621e843c88a5f14ae1c14294412380ae2d545a88b57045e2d6c4aa8a1f12ee10ac2c182030246078c1aa87df14b222444624123845e25dc5ab85830be2080c7b08c23148210ac7698ce5093636dc05e8a99082637e44ff8dbf1afe35b425484e712ae28fc0c28a730722015c5aa8b5116b63b9c2da8955143e034408a83eb1f023a541b48b010756171c462899b112229643ef82950842093415c82cb1e9e0f343678a270d1616044338cfb1d021d5451a89bf1db613f47778a6905be28bc2848a8903b6279c2a0812308220ef43c68422805b00c4322802d11b908be02b822f16a21e545ac42a996a203441f58187086209a414a8383020a1c7c527422f96b608ba12ace9509de0b6a127cb5103c60d54066824f07c108be1c9805716aa2d4408a8ed319ca126c6db80bd1532104c6fc89ff1b7e35fc6b684a909ce255c51f83eb030a29cc1c88e950862034431783e116b2106439483830fbe0a5415c810b01ee20c467d8d0f0eaa28d476d8f811e9e08ba0a9cee71dde29a42da888706023e047a781da80af015c5ad40b59ec2175a02bc39316a202d448480b516a2078c02b8b5712ee2d4c2ad8a8716a20b0c45589fd01a20d5428185d90dba214c46e815284a325dc3cc421b92ee2d4c2ad8a87115627f40e986af02a70d6c2f88152816b02d41c941db96b23d844188a76816b2d5c580805712aa287c5a988a903b62d440c382a5115627f418b80d1126e141435383cd0b8e1984580895516a622a4455896503f6160c29280b50a2a297410841db96a6015c4558b5713fa0c5c5a88a870ab625dc2cb88d303760da40fd81ff0d5e272c35d81d30dba20bc42680d10a09015e1c98b5100ae078c7878f4f1da6339424d8db7017a2a642098df913fe24445a9818514e60e445ab8b551b7e35fc32082c306aa03446b685030bb21b740cc819709ce2a1c254829f055226cc46e831112ae00c41f0816b16b221741f284191ec23b6c4188f811519015e1c98b5500ae0ac45a88187054a3c3c7a78ed319ca126c6db80bd1532104c6fc89ff1222061453983911b7e35fc068858906ba0b2c0b58b590822042c07b883119f6343c10d81db10ba3b6c7b08f811535015e1c98b570b2e2d4c2ad8a8716a22d5406884390332065c188825116022d644568781085e015c1d282030b8e102c4cb87df114e192a128cf0f1da6339424d8db7017a2a642098df913fe24446df8d7f1ada12a4273895710ba3b6c6e584bb16ae10e436e8251097e0c0c27f8a69110e2d4c2ad8a871396145c7a7818514e60e4477380310b6a257427e837f1ea60be41738f811ec2095221ccb5101a23b4c6db8ce5153236fc6fc8d7f1ada12a4273895710ba3b6c6e584bb16ae3c3c7a7849b017a104c4ff8911030a29cc1c88b55052a05ac08580f71dce33ec68785b51dde29c41bf8a690606221c27e84391ea60b9c7c08f6108c6175c25b84c514e90ec607180db16020e942e086a7182a0ec21b4c59706d1145e2b685168c5f1044218451796a6156c18b87d50e7a247c317425196a6156c54389cb0da2094428b83210ada1f5439e862f8c5e14ca10ecb51054a0872117cf0f1ec22a6a089c41b0872044c11784fc953f16d47698a9b14fa3b6c34b89f5142219121b4c36903f52a7601485c70f6922de25f8915106a22dc67d49159b6e12fc48a875495373b9c2da8eef14d229f20edcdcb1baa258c0ed89569533126c49d4a9796ba2c0454b494996ba2c044a449ef90ba27ba54bc9430a112a5651883be864b0c9409a4a7589e20a8a12bc5c504ad29b644888c4946f1aec16e49959dde0c0420d861514e923165808a368bff3bbc4c18a3905be29da12ac5d704a9095e2ff82568a8729b42a1425984b207fa34cc6990f6904a609481190ded092e77d824b1df90cfe4d3833e86f71e2c1bd87b2877f29e44ca837b882e0dea1ddc3bb077e2d9a231cf6116b23de47bd8f711ee61bac7b2846311892576769843909fa2574181464b85e6192a02acb4d01760152546c5ad130629f2544c5b509fa0b7c5178a7694eb175c53a4a6b898a29aa539ce950b3e29cc3ad4a83865607fa540c88d0de929f61bf888714ef174c4bd8a75898a3de4535c2a3103b12dc27842e785ce))))) (q (q (q (ReplayFast.packedGroup 6 0x9c091808516ad093e50b8953057d08be0148a2082472c041c980270246250c3b7883b045e093c3ca8b58849f009c09186710ede20ec3a585f3042a2d5a117c81f0db2217c2e58b5715be13ac39b865303fe0bac407421595be28220eac8a91001062e2fb8b230c4d049651a8eda82472d6c0138b51024a048c5ac81870f2a060e5a98a0b0aae11943c94123804e048c5ab812516a2061c56f894316b21e543c98b53090e282c43e89cd10ea29840c5858c824b0e4c091802716ae250c2cb8125108e060c2c0848d111a0dca0c1c8470aea2d444a180d1160228ac0ea89270d06042c38786dd052904960138b5703063c3c0918ed119ca126c6db80bd1532104c6fc89ff1b7e35fc6b684a909ce255c51f818514e60e4474a8cfb099616b4092868b0eaa28d476d89831dce3bbc7b08214824b339424d8db7017a2a646fc8185082627fc53981231da20e446df8d7f1ada12a42738957147e009c26585ad16ae021467d81831e1e3a547b081d514163a047738e890d2e3a740928edb1dde0852110c7c70f5508567c0807e83ab2b7c5a88943101e2c045ac859701a21a743a387050d761abc0ea86dd0db60a543c9824d0586121c42687aa83ab1abc35d870d0466212441b8a8514fe0a3c4cd899f0f2e14a20c1c02716ae060a0d9c6dd0f2506a60cb816881af2d440cc80d7052905d644182b90a05049674a812482a70c6c383412382462d6a092ca3513ea04943aa414385b2037c48a412387262d640138b570306009c5a8814302a6339424d8db7017a2a642098df913fe3a5474087c90e6e250c06882eb127205d41f5811509963b9c0c28a731b7e35fc787826902d6093c15483e70e520e0c20c8dcb1ada1f7c254829512ae12ec15c83bf1d12169474e812306f61a5c44383011f023d3c0ed41839172165c0b8c25112f21f720a9c02716ae22a40a988b904a1054e01381430e6e250c5a880d105d624e45ab88a902ea2c041f5811519ca126c6db80bd153237e40c2841313fe29cc74a8dbf1afe3c3c134816b049e0aa41f38729070610646e58d6d11461f7c254829512ae0ae407b810b14620efc6878cfb0eaa28d41bd81531dba095413c83a308dd050e0138b57010b2d4c43e8a870109009e5ae802716b5040e2f4883f0285009e013864f02062d620a1c5bf0cda0c12098c76f09aa256c0fa83c6816b106c05a4103804e2d5c5aa810302621dbc0a18b53115204ea0a1c48507d60e4c3c983e10312060c18840b59e9e02d209dc83b103e165c169829282632d5c013810300562d3436c881f16aa050c09883eb07c2257c09d82eb0bda0f4c41d413b804e20ec5ab80270db2207c27583d30be617bc2c186d90ede216c580885f0b2e145458f8b1903f62b5c44686a3132e05c40ff87ad135e04ea0a1cee71da6339424d8db7017a2a646fb8185082627fc53983911b7e35fc6b684a909ce255c51f85b5005633ec5a680270db2207c5ab84eb1e1e3a546e5883b0ede217c2cb84bb08aa3e0401889150be63d8434b8a350762221c76d87a7132902d67a982e7016a118c535413b884a099a098c81f16a604c430d88a90bda0f7c388410382060e4a096c3a9074611da081c027129e2d5c5aa810303e6078c41d812d02861e5409d412d9b6e339454c8dbf0206078c6e58dd5004e2d5c7698b55093602f420985911afe35b4254812c8207009c4a78b5716aa040c4848917028624dc3ca824d02772d4c454861b16021b6442f8597112e2a1c2ad83a5076207ec58f8b190642171c27d87b51336075409d856d0e7a17e42998689067504ee0ff837d065628b41c641039f02009c4a78f0f16ae3b4c5aa8db719ca2a646df849b017a104c2c88d7f1ada139c40f84a9067a04b413280cd001204c4134811512be0e0c0b582eb07ce1f7c27a87931e9e0a7c243847d049610b426f825d042a1374672849b017a2a6420985911afe12a46df84e7067a285c1728a7307223b9c2d2837f05861354402813b09aa2c6458f8b010ede1b642738d7f19ca040c5808d7f19ca2a44210833708560ddc28a8cfb0c862582081c103096a0cdc0d9873f0a85040e1bb8cfb09c2040c12d413b897a28fc34b888703b504c636c881f09d62d4c30d88a9150e156c1ff83df09be1c04354873b0e7e0e940fd82d305ee07fc190888b10f214741758a13140e10bc1718385123204fc4d08b1f0c8e26d40d4412d89ce13ac7c0894f1dce3c3c6e5883b10be1dbc58084bb00620afc7b082e514e60e442d2805704d204544af8387070605ac17583e70fbe106435387930f4e3d3c23e8a7d04de1a5c25e8a3e80af165c580876f10761b6440f8b530c3622a41d883a503f6097c2e382eb0655009e5ae802700ae2d643ca8b5082571e545a84123946a27d425f8a27143a20d2045c12b0d16191203fc8870602106c30a85d7098a3d3c15184631039018e77d8efd077a0f141d140278726015c5aa8b5116ae08bc5ad8977143e255401381e306aa03345ac85970275009e117805716aa2d445ab8b5b12aa287c4bb8b590b2e2c040138199032e0c4409d82030116094444681ef00fd009e6bf8ce51ada12a42738db71b9612ec02b8b5516a22d5c1178b5b16022d640918ed3093602f454c84131bf227fc6df8957147e061453983911dce16d44aa80d1022a0fac74a82950f26093415c82cb08fa) (ReplayFast.packedGroup 6 0x60c5ac8057019e022c5ae894316a20e4c0688b5b030e07cc5a982090a0a1d1408e8b5683071f345ab411d913a060c18d40af96ba2b842c1832281172d4c02b808b0f9a2d5a045cb510116078c067408b96ae3b4c5a980af082e3a546fc8e7f1b96339424d8057099a12bc1dc859f07222d745808b51072603445aa80cf03e62d6c0c38b5906fa0a1467d811d15321b4c46f89ff12220d74132828b1db621741a186e30116283c0ed428b815e3b4c6fc8ce50936047454c86d311be27fc4888b5506ee2d4c20b8e951cfe372c02b84cd095e0ee42cf839106ba2d741c980cf03e62c041be81db16b109960f9826483b72d440688b5b030e16247c082b1052a0b2c7a7879305be121c1088f0f044e221c20881da84232d4c4558210823b04741c94285908e1d141bd42658e8a0824282410f8576221419b84a8815f2d4c02b80af0f9a2d5a057c0af00ae2d4c087880716ae0862087cb51015e015c06781f316b6061c1938948815f02bc5ad40cb9db60992057cb57015e2d6424b8b5316ba015c57080cf03e61f34334842b06462c02057cb5916aa2d7424b810f16a6015c3e68669019610ac057410f96ba2d545a88b59019e078c14f8b4d03de2d4c02b81f30f9a061c24b87c7108e2b842198285129a1e1c3ac8201114e0ef202bcb57021e135c02b810f16ae033c0f98b5316ba22a409d4057819e043c5ab81e316a60a5c30d8219004e2d74146828b072607b45ad8b5503de2d6432c842706121e4c0da8056852f078c0f7828b051a07cc14b88e116aa0c9c0ea429796ba2c045a98b4d0bd220f42e4836316b6095438e8b59074622f445382d9052d0c9e5ac8317885622f2087cb57019e07cc5a881e306a62d6c0878327004d05f65ae833b0a21043e1ad80cf03e62d5c5a8835316b607bc5d988c716ba2c044aa8b5b16a22d4c50f88a916b2125c0878b5313fa22ac18b8b5d15b62b5c6118511163a05f41c686dd12ca1c342ad83690b75043e2848323162e2c74215838d0cd202943ef84b105e6086c087438d96b6125c5a988ab16a203444fe87c70ab6132401488ef05ba1a8c35d821082fb2d4c4558837073205f21adc0cf03e62d445ae81e316020d4c4aa8b4d0bd6211c51185c9109d0d4e1a980cf16a22d745808b5703e62d4c5ad839301a2105421f829f071a2d542078adf10fa16a45ac85150b06125c2158551014a102a1a9c0270726231c5ad4327918e2d745ac8b53169a17ac4558b5b0322126432c88c90f8e0ed4350833d04210a5e0b583b51549033e0678b5a84cb16942ff417d936e2d4a067c17d019e2d744f88b52819f033c5ab425b859223aa113c0d102d508665ae8671042906fe5ae8497019619a45aa842b037d07565ae81bf95be2562081cee70f16096a057cb4d086620fc2f48ae10ec622a42ba81d50af202bc3558187087a1f1c0df41019da63b9c1a98264819f033c0be86d916a6207c5ae81010c3602144548b5507be20ec1cd813b0b96009c08182c9122e015a081c08516aa05f45a9890905861b6440f855b10221c04013874116b203340c881650932072402c88a70cb10406067817d0db22d4c40f835b150e156c5ae841510761dbc2e5816b071a2d541d1810110fa085410c85f3052d032e20a84970195033e5ae8b4d005605f441f85e916a6207c1ad894f0e3a0e8c067816b145a089c2cb8b010ade0e941c540cf969a1b6440f835b0aea040c39a8a2b019e0c84445890d064e1aa4384839e87472d544a18adf02a5033e5a685e90aea22a451583c90b8a0e8a065c16b0cd2032c06788a6831b06340b443539ee23dcc37589fb0efe081c05a410f92aa2d4c4fe8a870ab62d5408789cd043a1aa436b89a706a50cee611850884370e0c447417d96b62d641df83c716ae2d4c0be8a87067622ac30288ef0ab627f41e7874d143e2d744aa8b51043620bc413882d070a1a8c10889cb0dba23941ac43c7804e231c1c9433b877e2d5c5a8839301a202145aa833b16b508765aa8adf099d05f61df8b5116b20f1c013817d16b6087424c88c905a90f1e5ac8b5116b6061c10e88c911790f161248247118501fe777807e87531f247698e8913be0ea21e1c769063502d62e8853f13ea3b6c34b8eef110e0c0405a43bf96a62d5c3e68b5116b6061c1c982a50b290ef63e68b5916b6061c45e43a99d3a099215bcb55051e0ada1d1c5e30c1e07ea1cdc8a90c360a641d2898d10010df62e087c30f6904f65aa8a0b02790dee2ba875d160210cc51588a90caa09543c0848d0b020cb2149c55705250ade4e1853485430adc1508b6686ef275c534435d9dce16d21adc7390d5e1b641cf43558e72229219ecb4d144618fa19dcb51053e1cb40134337918e35fa182c661125e0aa2181c82f103e1652087cb5316aa0e9c45f810e85f3054c5aa42f796a21f8439642e786220fac1f142e39456256c54042db96020e941d88a82835f06bc3e842938cde15ac29d427588220a4a059c1fb0ed61af433d4091812209d41e180b285b308041d2426584ca244c54f42bf964610540b542a98db21b7414a429f81a210540b5429387ca0f8a13cc1e3019a1f7c1aa42658f66096e2da8a7d15361ad434b42558ee60a120a1cdb719ca12a425d814284a316bc0ff417596a211640ba8830804f009c5ae41239d2a27fc3e48a0d0afa258c3e781e0804f)) (q (ReplayFast.packedGroup 6 0x43e0d48b5a8207004450040d593fe061453940d38a8a07ec0ff85c10b85033e2fa8838816b207c3ea84df0e8d013e1288b54805f269450c8a05079500b618c82d30fdd009e0178027169a17a43284027805e2d740678b2300ae2d6c7c08f0f19ca126c05a8db7017a2d5c7b08b5901a61f942f98607100a1ffc6fb80d504ee0fac13487291dce3a54013838312e2064c7a784eb0fee1e4c0e082b50826061419c834106920c4c4ff8ea9005a3a04027875b0f921d7c53c85a514fa1a5c2be8ed30431035601780d30be62d5c5aa821881a700bc5ae80cf1646015c5ad8b19163e303405a8b5716b203541f583e107120e1c1c180d1103e1b64580883b0b2e1c442e5829f0fbe0bac01380750f26070415a82c90a2a121c2ae831301a62b5c32d870104021afc0b284250e261c541d884a3137604e206ac02f16ba033c59180b516ae2d645aa8adf1286256410c86e501aa015c5ad8b5712e206fc013410196aa13ac40f86d906aa054a06ac4eb103e2d542ce854f0e720c6c0e8858c819f2d745ab80cf16aa2b7c01789430091034e0c88499035218ac21388a706120164550896a819f2d5c0178b5d00ae1354098894f041102d65ab802f16ba033c3b180b5148204ea05ac02f16ba02d45aa8763129102d605a802f16ba1d8c0678b57148204ea05ac057005e0e4c05a83eb07c22d744af8b57091e2c02068cb5b090a182c3c940cf96ba033c5aa8ae50b66250c017805716b21e5440d8b570d66203c27582d6819f00bc06788051006015c5ad80b516b2253c40d8b5d04d201341c187df0f261f8c5ab854f01a2160c22240d180ae00bc4a78b5716ba08242478b00819f00bc06785ef0be6157c5ab40cf805e206c5ae876302b902d60178b5d0c9d01fe5ae895b14820de2017cb59005e0e4c03f8b5b004e2d440c8849908de109c0c1408b8eba1f04377407f96ba1d7405a8b5716ba01fc5ad839316a20344148805705861acc57088290116250c13582a901ae1f540b88307101e1992045c07f16b60e4c111805680ff02d45ab86b316ba2b841c98ce5093635b415d86d3105200bc74a8df91ec226240c7875d094a27fc5398b5b1f02139c3e6810f1d020d0c3e48e8901163a740678f0f01a6132c13587c10ba227d43d985ad00fe00bc74a8df919ca0e4c05a8d6d10522d743ae8b570d662b842528b5b09ce043c1a187cd1d023a2474e8f6116a2034424d82bb0da626244ff8f81031e29cc04580cf1e1e034c13587c10ba227d44a489430f922c047a782eb020624e43418f730e0a155452386f680ff3b4476d89831dce01fa069ce951d123a743e48f4f16ae3b4c51f8ee706ba0ea40cd8100819f25dc08e40b596a22d643ca8056809b0354394402f96ae2d74017894316022d445ac805715be09e47878b5b0f2a125c06985ed072610d414f80cf07ce0fc42018ed1101e1a740268705016a10ac41080a50c2608cc528838e816b14545ae877503e6132c7738df916b2015c5a8879509ce33946b68b5b021e35fc254814709360aec369844b0b2227fc172859b072216942cb85ed1e9e3e047b0817519f602d4375822114fa1e7c34b8dcb0eda050c74540b59bf2339408784a9028e126c15d86d3089616444ff82e50b360e442d28db71ec22d6425a8283016905d6171848c81a700bc5ac8b5104f22d7456f894316020e4c0688435053e033c201880f0d3a1c14069824d17fa0aa40ba88410ae623f4398417582ea1e741d587dd111a23ec478417596ba2b7c4a18b01135a226a069c02f04f2015c5a88b591e9e0e4c5ae829f1286033c5ad8435080637e43ca84e719ca35b40878d7f095201340a381e919f6132c7738ed109360aec369844b13fe1644172859b072216946db8adf101e1a7438283f101a20f9c24b8f811e1e3d8406981f30eea088425a87550169034e5ae8adf12862c044d685150b062084420857311fa1cba05ace8b0eda1a5c53e8f711ee615043bf845f06de02d40ba80d30012372a110c5970d5e1c3436e86db044107a65ae884703d2250c58085750b0224ac17186610e1d09e65ae802f02e3165c45c8170805f00bc5ab40cf96b62d443148427019d04765ae8b010eba215405740cb96ba1d74245402f9da62d545ae8df916a23d845ac805719ca126c1f5828b1b6e02f41c980d1086a1054431895502560e0c1c38ee716b63e046b680cf0fbe125c13c8f4f057635fc2738793117a05a414a8dcb11be36fc0c284a9114e285415c82cb13fe051c02d802f0496166c19c834907220d9c7408891061a10dc74489df06e61dc47b8811d01950a2e5aa805707d62d745808b5116b21d74570828b01a210d4431832307060e1c5ad842b05190a2e5ae8ae10eba015c5aa8b0116a22d645a6843316b61e5424b821b03521acc43682090a2a10ac1458582851b1f7c45e428b904202943d4421f8ade087a142cb5d15ca1d7454b42258cce1ab40ff422396a20b0c0688b5507d609e40f183830a06088c112850e84cb2d74580875d02f9086e177821a8413257c4aa826883b71cec39f84e28367109c32c404d95be015c2d9875d10521acc18a84a50dda1c143e0804d0aaa12ac24981b28307033c013411d99f636dc02b8ce5028613042bd40cf96a22d6c0c882b505ed022e74a8a9480af2d740458b5300ae0e6c5ab408b96a2033c0f18b5300ae) (q (ReplayFast.packedGroup 6 0x129c19687050ab218cc29940438676148a017c08b16b2051c017804306b62d4a021cb5d16020a5c42f88190db21d745ad80c712fe1a3c3c9895f145a121c5ab84d50d662b84402813506ba19444e2837c805f051c14b808b10be206436c8b5d160200bc5ad81970332051c063877c805f2d545728737050a25644a1893d100a2c64215802f052e217c36c8b5b018e1a3c51689390d061c1433386b7028a2d5a017cb530d4a156c09e864d0b66282c01780430d0e0f3c15b4147811620ec5ae875d031504a65a6845b108e15d42e48a2b05fa17e44cd869b065626944d4873d0232199c54982590d3e075c37d40cb81e603aa04ccb5714821dda045cb5d16ae1acc7b08df90eba0a5c6bf8d6d047a139c3bc87571dce2c041c981f901962524265842b1482022c48e847513fe29cc0948b5d0eba032c4a4842b16b6022c23a829708422d5c520873712860e4c58086b3018e0bac156893905ba07fc333866103a60262094ced1039a0ab416e81c30cc2074c04c408b8196132c5ae82971afe35b411e84e70ef23d841c981f91dce2d5c6fc86dd055a051c4ff8a7302523b440e6808b038504a65ae87370116059a065cb5b052e0e4c0658b5d16022d5c57086b316b21d740638b5505d6089c5aa8b5d16022b8414b85970eba2d6c06386dd0332065c140877d06220c8c1a182ad1182083c106837d0a8e04a411242278f26121c156837d05ba0c642158a4108420cfc113868107120e0c1ae86670cc2171c3da82950d8e1e1408287f50a4d0d760ff888b036219ca19fcb5d0eba2c041be8597054a0d0c58b8b1d13ce07fc2b68667121e1984494892d0b8e1a6218ccb5d0a2a0c8c17bc95f0d0104a62ad8b5281972d745808ee716ae3d846fc875d052e35fc6b6823d09ce1de474a80c7019607e417b8737099604a45ae875d0e6e2d5c0658b01018e0ab418c816711a904a676882ad063217442cf81cd0252070a17bcb5701962d74580875d018e2d54156831906fa059c46a41c3852e35fc6b6823d09ce1de43ab898913fe372c7688b5d0eba252421584cb0e6e2d5c4a18ee715c21acc7a784cd16b60c9467d82f712c628fc34b80af1e1e0bbc44380030cce0b5c5498a911ee6070c524882b104a2932057c28516ba2c043ae833713ce27ac2b38099015d0c96580875d0b92211c2ba892b129a266c47385f90f8a269454986b70649059e1f78b5d1602165c3ae8b5b018e1b740cc81970efa0c44152834300c227ac0ff8567015e169c42240cb96ba2c043ae8b5b052e2d342e48847145607440658b551292250c39b892b067e046411281298dba2352065cb5d0eba2d3458085c903a20b8c2cb86510ea228ac423845b0d662d6c063868101820e241c180cb13360cac3ef842b02ce07fc37c847502510b1e5a68575107e2d5436c87ed0a261c1443d897c829f053c5ad8497021e2d743b1829f06aa22844e788bc829f1b645ae8b5b018e101424b810f0ec62d3441f8617097205ac0cc8a2d117a1f1c5ab842b0bbe051457084d906f2201458f8b190e7e1cec3828385081216fc0a782c70a710d6e5ab88190e450d56188839484af1d9c54386b300be095a1a9cb5b08fa124429142d996b6031c0fe8b530f9a2d5a12cc67704b1095e12b87aa82eb1f243788174843f2d343ae8b01144602bc301821e82eb3b9c4fc821502ea0b620e9c8290c3a074a1a1cb01143e25544458341118a25e2112c42b0d661c1437e86b7148e08921a0c88b10190cee166866685df071c3d382ee86132904184405b80b602fa19ccd6d13250cde50f89a2864f211c39983c2828f1d5c4c48147055a248a18ec5590e7a19fc0dc42519436094218cc5b1054e0c7216ac2d516b50c560f987fd0ac50b7635d85b105ba211c46b430d8e7a1f2c2b289bc83a3039c07080dd108e0742184ca870b0619842a989ca85ab125c16a41b98ab206e217ec8470e190bee5a989f3115e21c409b42dd8f820a9c16e42458eba2c7458b8c2116a62d342e48a23129a242c0c0824513a2129a17bc8131afe35b42738a1b13b50bbe34b82d9910e0b5e1bf81a885773bbc141429796ba0a5c5aa875d09d22522141c59305050a5e5ab82bb018e2d6c5ac84990d0218ac1c4829685772d5c5ac8b5d12aa0a342158658854b2d744aa8264852f10ac14642918e0a1564299428d96ba2c04065428b854a061c437428394720a0a143cb51054a061c2ca428385be06a64bd85d50351093e127895084f3221c4f482788353066c0d48a7484f33bbc20d830104d5044e76881251dde29a44438453022609ae30a85d7031e0a8c27881bf837e3d3c17e41139da20494777811284d3221c4bd819a801709fc0054251931627544288286849f119c508877082873b9c0a142158d2e0ddc26582148287050c1bb8eef05f5044e7688112843f087c5a642238a62130a089c22301c2044a092ce950249088e7688b550836298c089ce950225088618d87490e85085676989e883d31c142f081fe83a319940ff86bb0f7905d67738174839f262c12740c1801a03020e0c8130b9e073a0dfcf7b08f506a67bc858a83373de423d418f9f0213120c1ca790b6905d62d185b482cb0e442da415d94f216920a9ca790b59051e442844a828727d476e413b96460f5a069c97901a504b60968b5a826308545ae40c981922d5208ec49716b1) (ReplayFast.packedGroup 6 0x45ae8adf101e1c140a281550dba225408e4155802200540348b58828b05dc2d48660823b013c5aa839d134e07a408e8a8a825f04bc5ae4137944615a42e4866a825f009c0968b23162e2c740008b551172155406f80db13ee24fc38285970cc213e40fd81770e0215941ce88270c6207c4147853311ea072c186412d96ba00fe0138b2316a2061c4748b2316a22d5c01f8b5515be2c04096842b0646031c18a412d96b22c8c5a880150d222d4c6108b57007e2d544f989cd0cd20b340968b4d1602061c0088069066222ac2ba80c7108e04bc42c831502aa16f2096cb2316a22c045ab803f16aa2b7c155818718422c7458b80b9062a0c8c5ac842b0f2a11d45a988ab13e621f42978137005228da03dca4512c500fe5918b5116ae061c61080170022031c47483ef0fd627ac1888315049a2c0401f83ef002e004418880c707c60d5433e8aa4807f00fc215807b0a420c8a01fc669059a2c8c5a8869116a6061c4748b010fd60934063831513ba279c01f86c3028900fe5a882b3005e024c1558187002e00445a680b902be162416583ef06220f8c13a803f16b203dc2138793061604b443484d104e206b4115420996aa2d4c54382fa829f1b640ff87050ada053c133414592aa17240a241c787f214720e2c5c905c223644ce41b7859a1adc33484de82ef18d431c870082d32d4c3858407081505865a987370de5010e227804282a736dc13f8d6d047a139c3bc841313fe04046fc414d90761c345808682813b08fc208809c824f0cf413e83da815f125c0b4400f832e07b400788d48133104c06a400f815e07144a7819702ee2d4c74081ed0026003c5ac88a702923d845aa8b5d040a0a9c3ca83b5053a11bc23a82b5059a3d3c36c857502e605840f0852b068a026447f81270216086c34741279d2a04242cf85750db205cc5aa88e7038e253c5ae8adf1da200bc67c81cf0f9215f40a981271e1e1a3c7738a2d029a0bba093c5750db21cbc51282c7036e049a0e2c19716b2125c0b4417796b208245ae876f16022d740578197129e0ed45aa820f015e2d5443e8013001e2d644538b5d15be065c0f682050d7e28a42958345150e1d3c04c850d0fb207ec47f81770a9214f40e2858c841f081436c874f098e099c3ec8739125508260cb82b4834b2d7456f87d9113502be5aa8b5d12862d741048b5516b22d3410781970026003c45389c516021dbc0f680b9054e0a741268adf127a14540be8b19100a200c3f4876f16022d5456f81ed040a087c36486bf109a1ee413387810b0606940ca854d0e8602ba10fcb550e6e2b7c12f885f01be269c057c0af0439086e5ae876f1602252c591817c841f003c00b894484132d3400b800f128a2d4c5ae8b55169a250c0cb80b916b22b7c0f682a70db208245ae876e84130a740b4824d059a2c0439988e70a122c8c4dc868e83a307444a7883b0ede2c040b5829f080a28b45a685c9030220140be8b5683a3253c41d8b0100ae05ac104829f04ee28b40e8838a80e310ac1fd846e80d3229c16a406780d2019c115406b80d601c2078c0f11afe139c128420d8fa62d42090c0bd0826139c3bc407180e208aa075c12107fa03aa0feca9114fe26620e7cdb70b9e02f440984131afe35b42738a1b039d04d674a8e7f0b3e04d20ebc1d7102507e650d829319f5075e35c8cfa83a7093441d8502809f0384071804e83a32d342f4887683871e0c4a3857c836b35fc19c418b96b62d4c41980790695059e5ae8b5715c200bc5a8876310322c0414c871100fe0b4a0a7c8890cc5047e15c811e828f27b4111837113d102be5aa831b0c761f6a052ca2d082a2d342e48380812b255417b4061945a287c347402f96ba2c04063802f080a1d745ac8b5715c202bc5ab802f00c202945a6841516b6031c2028b59092e043c36e818703320d543568b55012a2d5c5378b5515c22c043ae834d06460a945248a47163a274c58b8a8f0dd2090a04acb5307f2025431b85ab061102be52988bc814b2c043ae85c903a101865ae8b5b018e00bc2028061082a2d6424b810f16ae2b84146842b014a22f433487f903320d545aa80af063a1b32057cb5b005e01845ac8497021e031c2028b57051a10ac45e819906aa2d543fc8b53015e0d320a2c6a7079901865ac802f018e2d5c0a2806116b9051645e8b5d08561d742028b01091501865ac8b57028e01845aa829716b6061c35980c7080a2d3436e828d08560c92030c75d16020df45ad80c7005e1014146842b092e09940528199169a211c08783ef06221df40a280610489051e5ad80c7005e10145ab828d08562d6424b80a515c22c040c386b30dba2d342e481670372053c43e82570636051c4ce414f96b6061c0178b59092e043c0638b55029e051416c4167852e1b745ad818716ae031c017840516b2125c132810f16a605145aa8b010e6e04a20a3ca2d12e905160cc821b06261f7c101821e81170c7c5a9402f805e2d643ca8b5301162d741cd8b56811700bc5ac879501162d540428b56827b0c6c2c641358de204d2045cb5b018e00bc38d8b590f2a2d4c0c382ab07de0e4c04588ab07b61e4c07b81b5012603aa045c0c716b600bc1558b590f2a2d4c0fe856303e62d74580837d030e14143a28b57150e0bac045413596a6105c0e689110d2e09e2045cb5306421a3420f8be31116)))) (q (q (ReplayFast.packedGroup 6 0x1e45ad82f51ada08f449d84131d0204242b9801507062d541c986db09963b4477381c510162d446fc82ad054e07c44ff8dcb0a06277c2cd81a314961a5c7b082ef014e2d6c027834c814f3a5437880cf1e1e221c089845304d608ac4f4824f0ba2286c17e8cfa802b0e0c5aa86db002a029c00a88ad16a5029e2b98b53049a1c3c543855302c1028e36282ef0641005612680ab015a0e0c5aa889f067a020400a81c510160fcc051810701f603f405388b50145029e3478a2d05de24e43c0848903161c3c2ee85f90e0a1a0c39787010a662a4c47b88f113421e844d289a90d3e1422051c24d16b60e0c5aa8393067a01f404081c51016028c1f9824d16b60e4c19e838316aa01f4040801700220714405805d014e0fcc0e2805d049a2d6c1c18b55113e0e4c19e880b05720b2c36d81cb13d6274c11180c90e0a099c35d81ff0a96159407440a796a2135c372834d0d1e2d641a080a705de15cc2f282cd084219a40ce819f03961c340a782ff01520af427640a389aa2d4415c82cb0db6028c2b980d3049a1c3c074854b066d028e1f3834d0d1e28b417789390ae617742f286bf059a028c04741cb8db60fcc0e2805d07260cf41c18b5500fa020440583e7069a0d0417785730bba179435f82cd08f2028e223844d014610b20e2c0270176036432841b78d5e29ec28641af9ada03c208cc4f10545017651689dd07b500de01b80bb01b2194201bc05d05b208a401b842b03aa2d5a01bc03709aa2d5a047c2cd0a4500de16c833d006e1b6441d83f304b2099448d884b07b62d3451685c9038a0cac22486e7134a076c19386b716ae0adc098808f035e161440b86af12661c9a047c08f16b9031602e83f3070e0e241c1833d04fa031421588bb05a20de431182bf12e607145a640c584520e1c1c1827d00ba00dc36c838907e603141148387070609f436c883b0712081440f827b05121f7c0578b58818b0c4431182e1103e273c3ef884b07b60a245a686bd036e131c0e5405d84522d541c38389070609f41a5833d07e6031402e834f00ba10ac19e834705a2207c4a082bf07b62d3451685c9107a071419586d902321b6417e4119823215d4236434f903e1b6441d82e1139e212c1ed8b4d145a17240e2832b036e04642ba846c869707dc102834b08522d621a5c6ff06961b645aa8b5709ae13540e887e9036d0d2e14480bb01b21942144c6d9068e0fcc41d834b10960afc069828886971bfc19e83f3169a28ac0e28b4d0db220ec3f381af0aea1c3a0d7cb4d0b920cf419582990302046447f87e5035d06de41d8733036e2d5a170c0c500ba20ec01d881f067a0fcc4e38527169a15dc2e48a2b038a1c3c236832b023109f65a887df11a904663828b4d0b9207fc08c870116ad017602e858684530fcc1a7842b010208a413e834f085607545ab427d96aa0e1c1c4827d06f211cc1a582e116ad0d2e01f83110c460d2c10d422996a2061c114434f890a11745ac434b86c20f6a017c02f004d059e0b3802682c305845ae433f92862d720d6c1ad16b905560aa8b5c829b05345ae41cb83962d72112c22516b904be0978b5c83a307445ae433d96022d720ebc1d716b90cee4a18b5c812b02545ae417182e22d7210ec21d16b90c161828b5c857f0afc5ae42db85b62d72171c2e316b90ce61d88b5c84ab09545ae433192862d72196c36916b90ca64628b5c864b13cc5ae4323881e2d7218fc8a916b90c7644c8b5c863321d45ae431588762d72186c93716b90bee4048b5c85ef10145ae42ef8e6e2d72170c5a116b90b764a18b5c84f709ec5ae405f80be2d7216cc94316b90b1e35c8b5c857727345ae42b78b2e2d7215ac8b916b90ace1a78b5c855721fc5ae42a5909a2d7214cc6f516b90a5e2b08b5c852712745ae402b80562d72146c32916b90a161d58b5c85030f4c5ae427d96022d7213cca4116b909de3ba8b5c84e3290c5ae426596322d7212ccb1f16b9095e6068b5c84a32c745ae4245962e2d72121ca2b07ee018206cc60701b22d42115cee709962782113cb4d120d04465a98a87022104ce4c786bb147504462ac840a811f137c36c8227134e076c088831b0e022d4c2b4813314560d340474227960215840e2422596a21dbc41d8288841f0b3423741c38ace07ea069c0d316b905063d087a30b85034e5ab820f028207cc304803f0ede1dcc5a882a711aa085c28186dd049a1c34580861f0bea1f542c180d2812f3a5451881c3024a025a111cb55134e12b2107c20f16022d7210fc20f16ba2c02107c9eb13ca05f45ab413f9ada03c42f58cfa812f3b9c26582ba807f009c10f8b51030e235401f89eb13ca068c5ab403f96b22d744aa821f16a2009c0c38b5d14662c0406389b10fd609343ca879316a6121c5ab809702fa274c4ee89e7007e0834100850101e62d541d3821d139a260456f815912621b3c09f858281e700e415383ef10d203cc220820f1699087e5ab8b5d0ede2d74591821f02fa2c020c4c189007203d4280421f92aa2d7210dc189018a1402107c0c500720abc04986748097006400f8021009507c607884a119f5072e51685c9063621fa0d6cb5515be203a0d1cb5d03e62c040be4155928624aa0a2c95516b904be580812e822f045c195412f87561422096c1a3051d047636e86d906b1013e5aa89f7127e04bc0278027025a) (q (ReplayFast.packedGroup 6 0x5ac20c84010c5e045404982a70236107406a803b0d8e1c0c14e8b5901fe229c1a9809116cd03ae05f803b01e9026e01389c91289020e013809716a62d6c5aa81150802024c05c82a7026e020c0138b5b012e04dc5a98b55022a100405c82f106ea03ac4e7819706220b9c1db809b08322d641dd846b06160ae446040eb804e2d54178809716b60454200809301720a9c46a813f052a07b415c83bb076e0eb418884d1007603ac5b340838236107406a803b033e009c5ad8097007e2d5c15b820716aa1b740cb877b0622067404189770e0a1f7c0bb8001056607ea0cfc13f052a083415c8015076609d45ac8b67112a0d4a09fc02701720b2c14a40e9826e37e404b802f1b6e06bc4b1813f19f603a44f14145828a0cfc5aa4145804e025c40581450ec1057e25987de816720ec1a3833d0f6e171c05940d18426009a04bcb511076025c5aa8347067a1d2c2f985ef16ae0adc0d2409796b6025c5a8834710761b6442b409796ae0adc5ab80d116a60c7c5a88347012d04660138b53150e0c7c05d833d05de0b7443e831b064207fc4cd80e30b8e195c08c40d1804e3d3c5ab8f6116b22d4409b819f169a02ec0df8cfb0b9e0afc0b38db7017a3a5478783471bee0cf4030818d012a0304068815f10be073c0d7883b013228c435384eb0383174474a833d0f4e07fc092888b06821bc419487811d01063601384991392063418341bf804e004400b877c832b009c0ca8243143224144798b53132200ca0bcc57102f1067e5a8883d058e1b7c370883d068e0cf451588b10b92295416d41478a5a2d4a09bcb5709ad04967738137028e04920c1c263004d0576453852282872d4440f86d90501025e41d815c80cb3b4c04b89ed06ee01940a1818280e301c45ad419d86862d720cdc30916b904ee09d8b5c831f1f745ae418b92862d7202bc3a716b900f60f981e30f6100e601c803d00ad06265aa8ed113be05320c1c30101f903a633780e881fb18542eb81bf01f905960e681650a36277c349896282f724ec409823d19f20a1c6b64179969a23fc3f84173969a23fc32841698b9228ac34a833c82c7036451e41619b9635fc46f89350daa1de204ec09d07d208fa0afc6d91afe07043dd81d682bb0b4c3a5414f905e1c420a6c4cb141d04de7738136828f27e410a413782ba060c2658a02826700fc787411f8baa047a07cced31dce0592025c1e30f12012c1a280f8816720ec059412d897a139c25d412586fe174c13480fc823f066c07e404f90d6013c024411781be039c08b411980ae071c5a94107854e13da07ec119031d038e07180df01ce28b432940fb83c60a8205bc0b7031103c60b4805681d3211c09b406980d22d6a057c0af16b503561538868811f10ac04740cf854e047a056c02f10c902a60f78860814f00bc2064097828e049203ccb51005e36dc05e827f053635fa00acb57000f009c1c18b55113e0e4c04080011016001c5ad85db118e121c17784d503aa24f41328b5902f6005424c82430ff224e433882190a9e207c2ce872102f229440ff87530b1900561c1808516a9001e1c18b55113e0cf4000880b002a0a1428a849f000e2d4c2d48322800f0cf400a838316aa227c4058001050a145424f85c70a1207141f9805d06560aac1948b5916b60e4c04080071206125c48087f900f1001e1c18b55002a0cf444f880b00020a1428a849f0b8e14240e283f300ba0aac4d589a9134a0cac5ac808106a62d6c1c9807d012e001c040869107062d5400a833d113e202c00082850a2a127c2e38509038a0fcc02e82ab13560cac38280970526187430f8700800f2d4426b893d07ce1a3c20c826510762d64382885f029a17740a7856d0cce1afc2fc888908f22da42268481000e270204bc38316aa227c0008015050a202c19e8b591ec2145424f85c70a1207141f9805d0652025c74a82ab13562d6c6bf839309963b4477380810db21fe430886dd089e2d446fc82ad092a1214240802f054e3d3c6b68305055236dc282823d0d761c5c15c827f026624ec2e8891d1d0203544ff87c9039a15f434b82df02e2028e78783e7110e20c40d44097867a202c28481c507e60174195838316aa0aac040835316b635fc1c984cb1da23b9c47c89e711ee0f9c347841900f21b6436e844f16a237e41568485090200bc6e58f4f1ada09bc1548db7047a042c15c827f127633ec418891d01aa073c07881b5039a12fc04b407993560cf4284804f055a1ed40b1866703fd013e49e883b04ca1cbc0b98220802b2d6c19e838316aa01e40e2880b0db600542b9804f01f602a445682f505de090c49c87050e0220bc05384d5014502a602788ad16a5029e49c870503b2029c41b81dd17fa1cc454888f70d95029e244870f0bf21cbc0ff8a9311ee14cc09689a08147068c281404f8ae60054040838316aa0e4c36d8b5b014615cc00a838316aa0e4c36d8b5b067a0714405804f014e013c1f9857301020e0c5aa83930db60cf40e2880b09ae13541a6805d06820bbc44082cd0cd2097c3f2851e814f2d443f582a70a06147c0f9821f130a0d341a082ef0c3e097a051cb53014e057c334883b059a2d640b984970145029e5a98a870aa6272c0b0404f87e615cc03c838316aa1b6c5ad833d038a202c17a804f09aa20ec02e870f0d06159c3f28924809f059c6db8d7f04fe) (ReplayFast.packedGroup 6 0x25c03988cb119e011c00280b9054e2d5c44f8b5900520f8400a82ef06421b1c35d864903a61e54152819a8053009c002889f012e022403988d1119e233402380b9028a0cf401f80a1145a03ac0648321063e00a2050c027007e025c09b8017008e02241f9807311a2233c46680b9028a0a9c1f182e7002a0aec363811d13960c82039c0a10112011c0028b5716b2009c04b80b9054e0fcc03983e1002a1b1c0e982ef067a051434780e3145a047438686830f2a15b4148863104bd01ce4f9855b150e238c45689e700e50286044809b804e025c04d88c7002a04dc4bf4091812e06cc5ac408b96a60c842ad865c801f009c5a98a8710fa025c18d811112da022c2ac800f01e200540fb4089800a02145ab4073913e051403980b1025d011e008800d00f60014023802d804e025c0cc80b9054e14145ac833d0d9e0bbc0a2899b134e07fc14686bd005a1e4c2438b531416155c205887d16ad00b601380970332004410080b9028a0a9c19e80bf00c2265c446802d03f6028415a81050d1d011e2e3801104020034002807b16ae01160a2833d113e06941388514800b2d5c0138045012e2d5405c800513fa18845ad81bf0c7a0c7c023827700f6003401a4047804e01145aa8097017200144fe831f0c7618840df863d028a210c01a8201056e07ea01cc02716b62d5404b80b9037e0a9c0f9834700f6140c0068020806b009c04b80b9054e1b1c08e84e5056e07ea012c2b7150e0d5c0fd401d950e272c00e81bb03fe18b401281b8803b009c0a2833d056e2a1c0be803513b20ca415984430e0a05da002c027003a001408d8091008a025c5aa809316b602e41f780d501a600fc0238823007200045ab8a87065a00a41084039804e025c002811b16aa024c1f780d5008e2d6c00e8137002e02440228039001a01ec013809701720a9c0cc850501a6051419e88ab143e0c94122825106ca1a9c26d822f064100e601383ef012602e40fb8311118202a407f83e28053272c35d8304804b051419e8a5114be145200ec02716b62d540a28097067a1d8400a838716ae01ec0be802716b62d5404b8761002a0e1c03d8b570fbe001408d809307de035402381e5145a0a7c7878091008a02e40a282a7067a009428286a700521b1c01c801d102900a6013833d012e2d6c05c8b550ec20e1c00a87df054e0a7c0f28a2d16ae0094282814500f61a9c5ac8045063e001408d809307de03540238f0f012209f414e87930fd220144018029090e14740d8801d01de03a203dc02703e60d1c13e401d804e025c0178005067a05140d88a451afe36dc6e58d6d047a048449d865f142e002c0488e7f0b32011454380b9054e046c5aa809307de0354023870500f6009c7698091056e025c05c82a70a0a011418f8ee7000a0804312828503f6146c15285c70d76007416d84eb1bf101ee363811d06061bea012c027012e001408d8b5501260fbc06a804516b602e40a2833d118e0b244a2817f068e1fa440187f3004a1a9c08b825e8053099412c861b005202ca00ec4171ec22d5c09a887900f500160228005028a00740d18b56803b009c04b8b5b01720a9c00e8089028a13545ab4089802e0d640cc802101a60c92010c02716aa02e40df80d6803b009c04b8145054e140c26a8b56800b009c00e851b012201145ad809701720a9c044825b004e2d5c0028b5b16aa025c05c82a703a6008409b83470fd22014401831f16b2032c0a28097067a061c12f82eb0d4d032e14e80e9040a03bc12f8823067100860138097005e36dc6bf827f0016008400e8e7f13f63b9c5ad8ed301720a9c6e58df9002e0a1c1ac83b9033205ec32f88df13fe1d6c0b2809d12223d847a780ca81df009c2148205012e02e415381d314521afc152880081d3009c04b80b9037e024c0a2833d05d61a9c12f80d701e6086a06bc02701260c440fb83dd01fe02a2065c6971da6032c07489ef0505032e787888705ad0276013835516a902260138005008a025c5aa809316b602e40a282a7067a07cc04481370fd2200c3f981bf07de1b1c17584310d4e02dc12f8b568113009c04b801d0a363b9c23380911cfe00bc5aa809316b63b4c05c8db7054e37e447a8d7f00160ee40448199052a032c5ab8027012e02e45ad808903320a5415c813f040202440228b550126051419e8a87056e0fbc4f389d313ba156c28c814705e621cc49081fb0b8e0ca44ce889101de2d6419783ad09a60272065cf0f053e0fbc21880b7021633ec0d781cf1ec204d2044c027012e1b1c5aa81ed0126009c5aa82ed16b60fbc1888089112a0ba2048c0450077009c5aa8401012e024c5ad80b9054e024409b80f5017e00ec06580d681eb009c04b8b5b012204dc00b8b5501720b9c0758b56802f009c009801703da09f2075c027012e04dc15b80d3028a28b41e88b5910460c7c0fd82030652229c44885b90d8e09f2048c027012e2d6c5aa8401012602e4153810302d601343ef80830d8e2d6414e879301ee0d2406a4083804e2d54200809316b602e415380ea808b009c04b8b5501262d6c05c82a716a61004041816b0122001402280eb004e025c5ad8b55020601343ef820d16ae009c04b8b5b16aa0cf41a380b902d628b40a284d50fe61a9c40187e916b21c140c6870110be224a048c02716b6025c5a98b550106040c02687df0172))) (q (ReplayFast.packedGroup 6 0x85c46a86dd0bb9001604b8001169a211c0a2833d068e0bec51582e3044e201430088ff02de1a12000c027012e2d6c006800101222512000c027012e00bc00286931b9636dc6bf827f126a00347738b5b00023c3c2c7801f0036082c05c8145067a2d647a7800f069a1a3c014879504863a5401d8d6d0e5208f45aa8ed112760bbc26580e30d06197c2e88705142e0b9453981cd007e053451f857d025a1f240fc8e80801f2d5c5ac802716a60c7c006809716b6000400280b9028a00bc153833d056e004c0138b53150e003404b8b5b00020014105814505de004401d800f002a0a5c1f0401396aa024c0df855b0d8e00ec03680130406115c0108039006a140c402850880232d4c1018781011500365ab802700222d6c000800d00f6001404b8145054e0cf40be801d16aa024c1f781e5016e020c5a98a870ab6008c5ac81990592231c24c815b00b21fa440183350391008e7b08027012e00740008b5b16aa07940418b53082e0a7c74a8dcb005e36dc00286930b1e39fc04982a707de02dc6b6823d017a24d42cc859f063e02e41758ed30022003403d819904023c3c105814509ce0cf46bf893b0a0a0adc32f833903f6285c2e3891106560b6c07c870509d607e46fc84bb025a12fc5338064803b00445ad800d00f6080402285c7005900060138b5b012e04dc012804711aa1b7409980d301720a9c281824d00462d4c0008457028a156c5ab82b710460c7c142812f0672274c00e4047804e008c73f8dcb012e00bc6db80050d26163c09b8df9077202e40128079126a27fc3ad8b5b054e140c16482cb0572000400f801b002e23540cc817b0cbe258c02384d109a63d3c0d589fb009a027474a8f6102e9011e0118b530002115c002820b028a2d544f98b5700ae087443e8a87041205641298046809b2d4c5ab8a870ab627cc43e840a808f279c0974025804e008c5a98b5b067a0514000845703e61424069882313a622ac12282510ab62d5c0128a9d028d00fe7b0888713f60b5a01dc8a7008e07da011cb5702e2009c5ac800108ae04dc6fc8b5b1b96025c0178db7000a1a4c2c7801f003602e40a2833d16aa3b4c2698f4f007e27ec6bf827f126a27fc1728023052a093415c804d04ee1454095842b00e235b42378e9514e611c411e80631276197c4b18a3f007501360138137004601340f988d4809b00045ab8457028a0cf428a8977093d008e0008b5516ae115c0a2833d004607cc28a804d12ee127a026cb5b16b2025c0cc80230d8e287c0f788a7028a0ca44488a588047009c000809716ae04dc5ad803f030e0adc36e809308ae0014011801b041602e40a282a7067a074c50f804d0a2a10ac02d80ab0b8e1ed416d82730e7a199c3df86b70465016e0a2800108ae0cf4026851516ae25dc24f404d804e025c5ad813701720a9c5ab803f03a60adc36e833d04ee25e44bb82850282170c13385c1093e15143824001800205c45ab404783da065c0a440439ec23d3c0d44001804e025c017800516ae0a9c5aa809300da07bc021800100de07cc0338047004e025c00282a7005e2d54049806d16b6010c033806f00b61004363850f010201f45ac84970899011e5ac802716b6121c002820b012e02e40a282a7067a287c023846b0a0a1a9c108404796b6125c16a85070899010e0138001012e001401782a716aa024c03580431b9636dc349858f026e2d6c01f8d7f04fe24d46fc89ff05ca01b47a7806f1ee207cc76980b909ce3a545398047090a35b411e87790cbe258c51f804d004e025c00282a7005e2d54049806d03de01bc5ad8001008e100403387df08d611a4287807d0899013609f8505049600ee07c81371bf2025c01780050d26372c6db8b5b007e35fc27384851ada08f43bc865f12c6287c7b08ed3000a082c0a2833d1dce1a9c14185d11dde27a4378803b1d01011e50f802716ae2d6c15b8b531156025c01780050002121c1538b55012601b40a281ef03e6019c037820b01720cf40ce8047004e025c5aa809316b61f7c2358469089a01dc03e83ae808f141435381ff064215644fe84da8087009c13680ce8003009c04b802f000a2d6c5ab82a716aa024c03681ef008e06643ef8001004e2d6c04b804703320014153802f16aa024c03681ef16b2125c0ae400196b2229c09b8b5b007e0adc00080050416010c4bb832d033a07fa023c79316b100160028b5a8053009c04b801512fd0016013808900523a040848047000a025c05c8145005e36dc153833d1b962d5c7a7889f00e63a540508f0f01363b9c177868f07ce29946bf84cb16b2038c20c801504fe1b1c0e980a3004e0224050809b012e02e4153804714ca005436381d3005e36dc6bf827f000a0cf40a2868f01c6132c1778ee71e1e01cc0148e811b960d1c186807b1bf20834460804d0dba042c0bd8ed10bba33ec32f88df0132048c0e68f610f1e06d40d78de3097e044a051c17d0a2a3d843ca842b04e235b41a9811d047a1c3449d816103c207fc32f859f0cce010c166820f0902043c3ef826f0626080c50b8ed1034a1f240e689250afa0dfc3f4814d11820ae405140a196ae00140b8407396ae02240238005004e025c05c82a7067a026c358834d002a04dc06986c704fa074c08e8203056e1c3419b8979031e070a01fc027012e02e40c882c9052900a6013808907e6) (q (ReplayFast.packedGroup 6 0x20ec0048b55019a02ec0df81831bee2d6467d81af031a050c5a98017863e0b4a00ac0270002000c002800d000e033405d81bf030637dc4888783031a06ba008c00100122d54008814b16b1004e36c800a8023009c00082af01260334009400980161b64013800b00120a9c12b814f067a2d5c44f807f056e0b4a004c00100160044548826504b2005414789a71356002441d870d0bba0c6c3cd868703bd0056005802700022d5c004886b1076005c00581d5107621ac44f833d00fe09c400a8172802f090c17787af1272177200ac0010e1a0bbc3d7811901be1772004c00b00222a44435883b067a095c12c82650e4a005c006800b0002009c00882cd16b21c540b18009003229941f389c9072e2d5c00a81d503ce10ac03a808f0d6e0d4c0c9848104ba021c3df8232803302145ab4017969a116c2e487bd034e0a3c4cd4011802e002c435883b067a199c386831b16ae00442e3899a802f006400b8b5909320e5c0428b56802f002c41d82ef002e039c35d81390ae6006c2e3813116ad006e00580e710760bbc35d81390e720374435833d04ae0964132899b0f7a26940d08033032a23c447681fd16ad005e0058001059e005c2758b568033002c5a68a2b0aea21ac41d82ef05c624e40b986bd0271005e013800305de058c435833d02aa0c6c329899b145a01842e685c716a6043419085770d8a017c3c0401180160004435883b113e04c42b9872b009e1eba005cb5b001a0004013800b16a2078c063801711aa06643be400b804e00045a881e300160b045ad400b804e00045aa886b16a2078c06382a716b628cc15688d50a061b745a6824d16ae0cf41778169025217743d2817c800f36dc0b340059d2a000e0138001001e008c6bf801d005e36dc13f8b5b03c63d3c5ab8ee7000a2d5476884cb16b20094001802700422d5c0028b55113e00740638b5b05ee002c00d80190202007c5a9848707e60102001cdf902f60ab40c2841319f227fc0d7859b039a0dfc0038a870005001e013800f16aa002c5ab8b531d020fcc0c48351110e004437580428007009c5ab8b55113e031c17b887d0b1a2d545ab887d113e002c00189ab06da001c01a4025804e2d6c24b8b5716aa227c06382f70016000c0c389810f8e163418d83170c91007e00080270db2002c02a883f16ae2d5444f80c705ee000c2f481ad016a07a41fa8126800b0074006802716b6030406381bf001600140128b59114e22f200ec001004e002c01580548023009c00682f3018e0cec0058b57113e000c068813c8017002c5a8802b003d002e0068001004e002c5ad8b55018e078c15381bf0022030400e8b57023a00a4543855b13960742008c00d004e000406381bf004a259c1f7808d01260a9c05382b1066603ea005c00d0002009c5ab889f005221f401780c703c60a9c5ad896705b2002c2b1818705160ccc484801f107e0b145ac8497117a1e4c3e3842b090619241bc896904ba08d4043853700d225bc10085fd100a1fec0f5400b8002009c0078b5b00522d5c543802d113e00bc16c80231afe054c01b8e7f1b6e139c6b6823d0ef20a9c003800b004e00045ab802303aa37e4008400b801609fc20985990eb6132c43e804b1da23d3c77381cd031200fa008c2ad19f206ba003c001004e00345ab8b5b00be227c43e80c703c60a9c215827916b222f40038b5700be2a1c101819b0072036c00840078fbe0c3c22881b700720f140038503014a0f0201cc2d916ae227c17c402d801a009c0008b57113e00a443e802f018e078c15381bf0ec208b40168025068a0c54130829d06d6118411c8237085603b201bc039006a0034000802716b625fc0f1803680731e545ac4035804e00340008023069a031c0f182a7023a1a3c1f982d906be0bbc19e8129006900a60068001004e031c0f18b5307e600a41ec8b5b006d00a60138029169a2d6401c889116a60fcc06388db05ee0a6201cc02716a60fcc01a8001001a009c19e802300522d345a983f3018e078c02e83d911aa0bdc36e8b5b0f2a03145aa86e7025100d6006802700020cf406381e3054e2d5c1ec850305ee001c124824716b62d5c00e876507da10ac285402d8002009c01781e3054e024c1d082308053009c1568000804b00340138761070e1f7a011c02700022d6c2f38b510056007a010c001003e2d6c0108909005500860068027082a02ec0b5800d004e2d5c5aa886b113e0d340808b52803f2d5c0068027169a02ec20a816b00022d3400f82c3049a2d5444f886b004621f450583230632008418f860c804700340138b4d069a2d4a010c0270c721864140401f801a009c5a684150176007c0b58b54803f00340138001169a02ec5ad801f0046008404f805301ca212a011c00d004e2d3405d8b570662227c01182bf069a04045a9402396ae0cc444f80488043009c5ac8497037a2e9c4538522803f00340008027169a2d6405d8b5716b60cc444f8415003e0afc09d884b069a02bc45e808101ca2d4c3eb8101013e05b200fcb570662227c024401d804e00045a881e304f9004e0068027017606fc1f781f7016e05aa007cf0f001b2d6c0138001026e0ab40698650800b009c0618050800300045a6825500022d34423833d145617240a2800513360cac00686bb03020b8c246400d804e025c0008b4d018e211c19e803d02a2) (ReplayFast.packedGroup 4 0x2d6c5ab80010006062c002400380120006007800d0002009c0038b5501262d6c0df800303c602b411d824102be16da001c00b0db20d1c5ad80031076215a007cb5b0006002c19e8b57068e07d423f849f0be60004006802700162d545ad8b57068e0cf423f81f5093e080422b807f04e2003c083860d0449003e00581791699001e00586d9004e002c05d8b4d107e009c05d8b4d004e03640638281004e002c05d80d9145618c40ab400580160cf41a3817c8007002c00185e90016000c002857514561b02002c001001a002c0138003107e004c0048b55017603340df8183058d000e0038027001a00040058003000a003c0048b551da62d3467d8011019a02ec0df81831bee173c05e8d6d063a104c4ff8ee716b200547b08f4f16ae026441d82b7003228c400b801b000e0004006802700160014007800300123b4c5aa8b4d1dce033405d81bf030600446fb8cfb0b9e02f46b6831d0132104c4ff8b571e9e3d845ac801510760adc00c80171462004c121818d012a1c3427581c080372d4c73f841709d61bc43d38124802f003c002800b01c2036c01881cd06fe1a5c44380fd12f6106c08f8eef0ebe28444f486f11d02005c0a140198002009c003800d00162d340088b57056e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440008080000080a0002000000004040010084004000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440008080000080a0002000000004040010084004000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440008080000080a0002000000004040010084004000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 74, 86, 91, 100, 114, 122, 157, 173, 175, 183, 207, 215, 230, 234] 0x440008080000080a0002000000004040010084004000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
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
