import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14b8e6)) (leaf 0x1e62ec59893)) (.fork (leaf 0xe61ac33863) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f636c6985b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15787e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf21a432849) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744a81d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1706d929e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xde1a433827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023846e8d1)) (.fork (leaf 0x1722644a889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x19e32c6384f)) (.fork (leaf 0x108177) (leaf 0xce595242))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1da1b42682d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee35c63897)) (.fork (leaf 0x13a2344580d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x165ec4586)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ca1b434865) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1d432855) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21b43584d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba35462855)) (.fork (leaf 0x15224444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2bc5388f) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1538f6)) (leaf 0x1f22e45a839)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c234467851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1de1bc3382f) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1822844e891) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23646b899)) (.fork (leaf 0x16224447889) (leaf 0x12b826))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023e460881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14c868)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd219431845) (leaf 0x12222408809))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d232463889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2b9)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0x20220430841) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1de2c45788f) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee65ca)) (leaf 0x1722dc4c839)) (.fork (leaf 0xee1bc33827) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d62ec568ab) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1de1bc35867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1822844f89d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12a824))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc48831) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14e86c)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c658c7)) (.fork (leaf 0xfe1dc39837) (leaf 0xca58d240))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a453889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1da1b43584d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23a472869)) (.fork (leaf 0x17e27c4d897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623c45883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1558fa)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe21a433849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2c45682d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x10e1c5)) (.fork (leaf 0x1021c436851) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be3746d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x5602c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x161ebc296)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xe619c31843) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16a2744a893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae33c63847)) (.fork (leaf 0xe618c29833) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x18ff1862e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d61b435863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2f45089d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043f879) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1736df2a0)) (leaf 0x1722dc5a899)) (.fork (leaf 0xde19c31827) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x10613d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1021e43a859) (leaf 0x122894))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21bc3382f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15e2444788b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622bc54831) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x168eca29a)) (leaf 0x17e2dc59897)) (.fork (leaf 0xea1b432825) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21dc39867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1131a7) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be2844f88f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1de2fc5782f) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1548f8)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xf21a433865) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca354648c5)) (.fork (leaf 0x10a16f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1c22844e821) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1a224446889) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x85)) (.fork (leaf 0x16e2d459833) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 52 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x164ec2582)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1ca1d432863) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b234464889)) (.fork (leaf 0xfa1d439855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235462895)) (.fork (leaf 0x14624c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1528f4)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc5588b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c631461883)) (.fork (leaf 0xfe1bc3384f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c22844f899) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b454831) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 51 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16ced229c)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x121812))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722c454889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1b43282d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15687c)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21a433829) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da394628a5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021f43a83d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f45682d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1cc31833) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6585b)) (.fork (leaf 0x13625c49883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd619431843) (leaf 0x6a054)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1616bb296)) (leaf 0x1ea2d459895)) (.fork (leaf 0xd619c31823) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f636c6585b)) (.fork (leaf 0x16a2644a893) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2b452825) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x18bf102ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21a432829) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1508f0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22844c889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021e43b839) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2b45588b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x10d1bf)) (.fork (leaf 0xe21bc3582f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2744680d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1686c929a)) (leaf 0x1722dc4b837)) (.fork (leaf 0xea1a432825) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1d636c678cb)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de33c5786f)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1b435865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4d897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15226444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e6f52a6)) (leaf 0x10e1b9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e234467851)) (.fork (leaf 0xf61cc3583b) (leaf 0x124818))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2b45582d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca324628c3)) (.fork (leaf 0x10116f) (leaf 0x11b806))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227448821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1b235c4c859)) (.fork (leaf 0x14224446889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x20238460881)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 52 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 58 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1646c1298)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1ca1b432863) (leaf 0x15222414809))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b232462889)) (.fork (leaf 0xf21d439855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2bd)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d61ec35863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3646a855)) (.fork (leaf 0x14622c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1776e75cc)) (leaf 0x1822e45a899)) (.fork (leaf 0xde19c23827) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1ec3983b) (leaf 0x123816))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63cc69873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19631461883)) (.fork (leaf 0xfe1bc3582f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x14227c4e821) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1822c4568a9) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16bed029c)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d197) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de344678cb)) (.fork (leaf 0x1ee1dc39837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1722a452889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21b42682d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19626c45883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1857032aa)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d21c434867) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43d875) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2944682d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13625449883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce19431823) (leaf 0x5b036)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1626bd296)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xe61ac31843) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a232463889)) (.fork (leaf 0x1e61cc31833) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1131a5) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2b5)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d61bc35863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c63867)) (.fork (leaf 0x13a2544681d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c69853)) (.fork (leaf 0x2022043c861) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x151872)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ce1dc33863) (leaf 0xba15426845))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e434859) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2023045c8a1)) (.fork (leaf 0xde1ac3384f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14227c4e899) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15e27c4888f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c457831) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1696cb29a)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21dc33837) (leaf 0x120890))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a453889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1b43582d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x107147) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x128820))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x181efc2a8)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd219c32829) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da39471865)) (.fork (leaf 0x17a2844e89b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1021c437851) (leaf 0xb956b236))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16629c51883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23646a899)) (.fork (leaf 0x1a228448889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x87)) (.fork (leaf 0x1762d459893) (leaf 0x15b6af55c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 52 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1656c3584)) (leaf 0x17e2e45b897)) (.fork (leaf 0xea1b434865) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e2644b893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d236464889)) (.fork (leaf 0x1ea1d439855) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3646a895)) (.fork (leaf 0x18628c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17aeee2a4)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c2782f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c22844f891) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1c23646b859)) (.fork (leaf 0x12223c46889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10615f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456891) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x116a2b)) (.fork (leaf 0x1b22644b889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de37c688cf)) (.fork (leaf 0x105177) (leaf 0xcd593242))) (.fork (.fork (leaf 0x102151) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22e454889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1da1b43284d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x15a2444688b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1822c4578ad) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d21a433849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744a88d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61d439833) (leaf 0x11d80a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a625c49883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x160eba296)) (leaf 0x1722d4598a5)) (.fork (leaf 0xd619c31843) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13a2644a893) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1578fe)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2844e88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x150870)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ce1bc34867) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1722844c889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be33c6584f)) (.fork (leaf 0x10a177) (leaf 0xced96242))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762bc568ab) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (leaf 0xe21bc35867) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2744888d) (leaf 0x129822))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1622bc56831) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 50 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14d86a)) (leaf 0x1722dc53837)) (.fork (leaf 0xea1a432845) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe21b43582d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3746a855)) (.fork (leaf 0x19224444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17def42a6)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e234467891)) (.fork (leaf 0xf61cc3585b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1aa324628c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1c22844e891) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23646b859)) (.fork (leaf 0x1a224447889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x2023c460881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 58 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14c8e8)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xea1b432863) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a232462889)) (.fork (leaf 0xf21d439865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bb)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744681d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x12622c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622bc4782f) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1776e72a2)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1762744d893) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x108153) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x18e31461883)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1c22844f89d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e22c457831) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e8ec)) (leaf 0x16e29c4b837)) (.fork (leaf 0x390360680ca18822024) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be35c6785f)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be344678cb)) (.fork (leaf 0xee1cc33837) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622a452889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21b43284d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239464869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c698c7)) (.fork (leaf 0x15623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x184f022aa)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe21a433829) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d2394628a5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae35469893)) (.fork (leaf 0x102a03) (leaf 0x12581a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2b45288d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1151c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12e25449883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce19431843) (leaf 0x5a034)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x161ebc576)) (leaf 0x1722d452895)) (.fork (leaf 0xe619c31823) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x102139) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x19231c62889)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1161ed)) (.fork (leaf 0x10e1a5) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x2b3)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d61b43582b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2844e81d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043e879) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x173ee02a0)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d639c728e3)) (.fork (leaf 0x13e2744d893) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43a839) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023045c8b1)) (.fork (leaf 0xfe1bc35867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19e2444788b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822c457891) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x168eca592)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0x1ca1d432845) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d633c6584b)) (.fork (leaf 0xf21dc39837) (leaf 0x120810))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023c4768d1)) (.fork (leaf 0x15229c52889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x105147) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x11e23445883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1816fb2a8)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219c32849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e63ac71863)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x10e1d1)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45282d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca35462845)) (.fork (leaf 0x1021c437869) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14e29451883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x16228448889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 52 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1656c3298)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ca19431845) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2644b893) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1d234464889)) (.fork (leaf 0xea1cc32855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1b235462855)) (.fork (leaf 0x18624c41803) (leaf 0x12789e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a6ed2a4)) (leaf 0x1722d454839)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a631c61883)) (.fork (leaf 0xfe1bc3382f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1822844f891) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4780f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822c456891) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee1a433863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de344678c7)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x121892))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1d22c454889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1942682d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3646b897)) (.fork (leaf 0x13a2444688b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1568fc)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d21e434867) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b635469893)) (.fork (leaf 0x1021f43685d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61d439853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16625c49883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd619431823) (leaf 0x72064)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1616bb574)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1c61ac33863) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2d452825) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744681d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b635c69853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x172ede2a0)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd219c23827) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x202384688a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021e43a869) (leaf 0x122814))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13e2444788b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1f63cc758db)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1686c9590)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1ca1a432845) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b633c6588b)) (.fork (leaf 0x102175) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x114a27)) (.fork (leaf 0x10d1a7) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x154878)) (leaf 0x1141b9)) (.fork (leaf 0xe21a433865) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c48851)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124898))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622b45288d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x108a0f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1822844e821) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c23646a899)) (.fork (leaf 0x16224446889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 52 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 59 0 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x164ec2298)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xea19431845) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a815) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d232462889)) (.fork (leaf 0xfa1d439865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2bf)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x18622c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x152874)) (leaf 0x1822e45a839)) (.fork (leaf 0x1ce1bc33827) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d6394718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1ec3585b) (leaf 0x123896))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a631461883)) (.fork (leaf 0xde1ac2782f) (leaf 0x11a804))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1822844f899) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2023f4768bd)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 51 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16c6d129c)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13225c4a889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1d22a452889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfa1b43284d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1962ac45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x185703604)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xf21a433849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a26c4681d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021f43a85d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2b4528a3) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x6604c)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1626bd578)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xe61ac31823) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b232463889)) (.fork (leaf 0x1e61cc29833) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b7)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e636c698c3)) (.fork (leaf 0x20220438841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ce19c31827) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ce394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021e42c839) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762b45588b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac3382f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14227c4e891) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4888f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c457891) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 50 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1696cb594)) (leaf 0x17e2dc53837)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1dc39867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a453889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623445883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15587a)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d21a433865) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622b44682d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1021c437831) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c629c51883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b23544c859)) (.fork (leaf 0x1a22c448889) (leaf 0x12c828))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x4f01e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 52 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x165ec4298)) (leaf 0x17e2e45b837)) (.fork (leaf 0xda1a432825) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d432855) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe21b435865) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b23544a855)) (.fork (leaf 0x13224444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x153876)) (leaf 0x1722d44c839)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c234467891)) (.fork (leaf 0xfe1ec3585b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a632c61883)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744c821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235c64859)) (.fork (leaf 0x14224447889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10915f) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b448831) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16fed829e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xde1a433847) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1422644a889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3446788f)) (.fork (leaf 0x106a0b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x15a2744688b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1622bc56891) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x188f0a2ac)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2844e895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3d85f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11d88a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a626c49883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x2fda14ec9cd190a271a071c0e317dd0a6e4d78bf88533273464389ca8513410c0a59044850f310c115428387e22fea140c3a118c20e7213fcf711f0909f67ea81491fad09ee831827a84d709ac836427b84d641aa139c27317f109e654a8a93180d07460e88bf3108e210213bca3b0bb2096213ac64b0c0109ce1b68c5106dd09c6808846f202509be82b852320b109b64aa8c7b12a509ae833814d20d1099e63183a484b309645f7424b9316092a12dcbc117b9096635f8c890d81094e3fe87fb0269094605d81348497262409a4249819a03e409e424781a204f2120c9011295089e2198c51086908161028bf8844326443fe86550c01087e16482c3026508765fd842f086e012c235813a8437270c08a89c884332e9c41b42178e3a1eb210ac233188a08b2108cb67197a2d8a107ca6314ca04d2106c565039a05c4114420b92562c5c4a5420393a6080a104c3b9073e081e1a5834d026508160fd89ab0407275c09e42018e3a299437841ff81d203ac09d41fd92de25cc09a41fb97f2269c09089aa83f307cc0fac343067e04ca0f9c2cf033d07c61a48347026507be84490988337066c77241ed83363b8a0f5c19b1dc107a60cd8ede83cf066c76e416782ce37ea0f2c1671bf1078e0b38df683c3059c6fa41df82ce37ca0b7c16f1bd907760b78dea83b705bc6f441d982de379a0ebc16f1bc905e60bc8dce83ab05e46e641d382f2372a0e3c1791b9106ee0bc8dc68373002c6df4197832e35ba0dbc1971ad906ae0cb8d6a8353065c6b4417b82f6353a0c1c1831a7d06960c18d3c830b06146984175830a34ba0b6cd2102da05d468941a382da343a0d0c29911d62fea0cfc3b1073d06763db8c7b0f69066e76c80011db50666041807c830f299c5348134803f2fdc176801f05e906066a38d4902fb185c5f941799b86050c6e2416f9bc2378c39141619bfa37fc0b08bf082cf37bc0a38df082a336bc6d68c2b1b09002e6b9800b0312065c6d481511abe35bc6bf800b032e05ec6d481511b5636446c98d851af635b40cc8d5c82a3366c6cc8d551852355a005c19b033a065c6b881891ac6061c6a981831a8a06040b3816f02f205f40a8800b212e425466a400b8016338a0a8c15119e105f60be8cfa82f305e4684416f82de34620b3c1671a5106060c08d36833b35cc6c1419b832e06240bd8d951b2e36146b98d7f1ade35840cccd4f1a8e30946a4416d82da33f409f8cfe82db05b468041979aca05146b3418982f6061c6a8417b8312065c0bd817502da348c6928d1d1a22344c6868d01013233fa0cbc1851a6506260c18d40830f061c0c281811a69061e0c18d42830b34ac0018d2c830734e40a08d3a8303059c0bd8d2682cf05bc0b38d1682df05e40b78d0682f305f40bc8cf882fb05f40c090952126334a0c0c00b19c105f60a88cee82f7059c0ba8d1482cf05bc0b38d0482df05e40b78cf682f305e40bd9093212233420bdc00b19bd05e60a88cec82eb059c0b68d0282cf05bc0b38cf482df05bc0ba9091211e333a0bac00b19b905be0a88cea82db059c679816d02de42348458cca82df002c66c416d82a2339a0b3c16702da423c8468ccc82db002c66d416799d205465f58ce480172f9c66b4009801231cc005414f801231c4005414d801231bc005414b801231b400541498012319400540078012312c0054005800a305c0034147800a30540034145800a304c0034003800a304400340018002303c00141438002303400141418002302c001413f80023024001413d97da2fa4601413b97d62f9c600413597d22fb45ff413397ce2fac5fe413197ae002a097cb31001504b6597800a82572cb40054129948e002a093c91b000d049648c80068247245c0034121922a001a08dc913000d0456487800682272434003410f9216001a086c8df0005042e46d80028213235c001410791aa000a082c8d30005040e467800a82031cf400340ff8e76001a07ec739000d03ee39b800681f31cd400340f78e66001a079c72f000d039e396800681cb1cac00340df8dd6000a06ec647000d03463228006819b190c00340cb8c7e001a063c63d000d031631d8006818318e400340bf8c6e001a05dc5ff000502e62fe8002816f17e400140b58bea000a059c5ef000d02c62f68006815f17ac00340ad8bd2001a055c5e7000d02a62f28006814f178c00340a58bc2001a051c5df000d02862ee8006813f16d4001409d8b62000a04dc5ad000502662d58002812f001c2d480048127001c2d38004811f001c2d28004811b001c2d180048117001c2d080048113001c2cf8004810b000c2ce800080f7000c2cd800080f3000c2cc800080ef000c2cb800080eb000c2ca800080e7000c2c9800080e31614004406f8af60022036c575001101ae2a6800880d3152400440678a8e0022032c4ed0011018e275800880c30fac004405f87ca002202ec3e30011016e15f800480b30af4002405785760012026c26d0011012e0a380048093050c002404782160002020c105000100b60578004805702ac0024029814a0012013c0770001009603a8000804701bc002402180da001200fc06900090076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x66a0e3ceb9038d06a675b81a883cf3acc0d24007886e079c0038eb106ee3b02003c0071d9d10de74d84359d0e10ce73884319cb610be725842d9c6a077e71081d782c2383a0ddcdb30301058619a816103be075c6ea8db1037505860b08e00866b36740f7cd751b0d05d66868174836f342c0ba419783de065c0db907e832f065c84341ef83de0cd40db907c866b065c84242898512410419a903885130a248254347868e40fc19a9036868f0a24824432d865a40f419a9034865b0a2482341ed83da0cdc7e941ed84fa3f7a0f5c1eb066e3f420f5c27d1fb907a60f483371f9907a613e8fd883c7078c0f483331e0907a619e8f1283c70cec79041e183c2078c1998f0283c70cf478841e186763c7a0edc1db03c20ccc78041e1867a3c3a0edc33b1e3907660ec81db06663bfa0edc33d1e19076619d8f1a8337066c0ec83771d9107660038ed6838f07b40e383771d8d071e0038ed4835307ac0d483771d8906a60038ed2834b07a40d283771d8506960038ed08347068c0f181851bb2076a0d1c1611c0906060c081e103b2071c6eb418182c2380a0bac1a9065a06040d2817503460d1a215c70717e510a652d86fb0fe20f7a15bc9d513a20adc101442782be0d5a1b3cb7b17f62e045be8367086d04460a183f5022e04421b1c141012a01f215acb7b06c50a165fd846d0569096e000828b07e60a12029c04f00a62c7c3d640098012096a211c14104e909de13b8bee8443050411041d1838a0742100c143040110861158c3d045d107e5f988191902205a0a7c3b7029e12ac2ab857c844f089c5fd441d902a2fca20dc81317e5106640c8bf286d30da45fc4417800223820a5c14b16651056002891e8827053c2be4411828a1922207c9ad17f110364d48bf8880f0004142440593562fe20a4c1491491100e2178bfa87fb050c088437186e22fe21b7c36f17f10fee0a3873e87db050403e42ed85da2fda1f5c13f005d0bae1758bf687d310dc5fd43e7885a2fea1f2c43317f50f8e2188bfa87c310d45fd4195832a2fc20c7c18f17e1062e0c58bf0832306445f8419383262fc21efc1430de10bd617a8bf685e70bcc5fb43dd950e2fea1edc00917b90f664088bf281b7036c5f743d78d8a2fba1e9c1410c010f3e3648bee879b1afc5f743c78d8e2fba1e2c6c117dd074e3618bee835700242c3418583a606ac6db81511b5a36bc6dc86d51b36367c6c48d73030906ae0d583c5035635cc0c28d8b1aea06a41968181034a05d41a381a31a16306c68643c59b0a36246b98184875f095c11a43ab9f360aac7ce418d831a2fc21ccc8870c2a1a721c9c3fb026503860708bee868f0d1c68f426f84de41721c6c26f20b506ae0d58da4830306046a5432d865a35621c5c2cf05a62c7c575438997e6184c1c3cbf3109220521c2ce83109a3a12072cbf3108e2064072883e87033e6c4ec8f9c86ff07d41da83a486f31f440df813d000a04ea1bbcebf04c63af21b9ce911d063a1462342f185e22fda1b6c29506d10dae103851086cf0a545fc43658ace08d21b1cbfb16fa2e045fc8295085d0d861d18c5707390d7e58f82c315d50d764ea89d1180d0d6e5fd82950a3610ba1acc62d0431098e13188bd17dd0d5e11d822a86ab08ec1158353839e073409943518e421eb20dcc37d13b22fe20c4c7610ec604d20bdc13f0b7105e63ae8757026905be5f98819192220520b3c6fb1021002e1a8835302ce05bc0c18ddf02f2002c6b9817b1af606e40a88d8c801706e40a881891b22369c0058dc086a7058470443519c3638320eac1611c0d060e0ea83510356369c0c181891b250d466de81ab1b4636646cd8dbb1b5e30b46d641ab8306363c6b9818582da35da0c1c16d02f635f20b6c1ab06a20d4c0c18185068e05b21a9c1811a990d461968d5a868f346c2ed8d1c800f3b2c0038ecc867b3c1c0028f0886772fdc78a82d31e2d0cde19b8bef1f920f5c7e543379f9228dc7e5433597ee2fc481884c1206509be137905905ce415a137c26f17f506de83c814f20f5065e8408009210506260bd8d81032e0cb40c48d5e82f706dc19a818102f50cd61968d5c86673be44848efa865b35543188d56865336b46d786e50dbe04f2192cf471eb63d747a68f4f1e82317c79c4323827a051409d431f96f61f9c5b3431b80020b2c18d431d929625542e78313027a256c603431392b20c4a18dc28b05090c5640b8bf28627257c09e431185d20c2a186c64b0c9a04d210bc21702690c2e492892b073d0c265f98b7d102503de5f980b3027a03dc07e8812860f1ec407380b3027903465f780c701a21b02180c9a517f10bf64078bf281cf1eb407387b085f70ce4197813a85f322dc38d87ac85df295452b813485d30ee45fb42e7971e2fca172cbef0d860af4171c6cf02790b661e883a080b32fdc17a801f17f610dc217805905b10b6e5bc8a4d16d10b66025813a859b15ac1d0403b83fe04ec01d80c8859307040b8856b04ae08a2161c923125204d2160c46b08da04ea15fcbf9135632a44d642bd97de1b0c06086be8577269c5fc42b995022fea15bc7cb180d0ad608e822685672fec236811d08650ac65fd846d023a10d2157c25d055b054c10a426fa0ae41641378b7f17f10aae4f289df02790aa654e8aa1180d0a9e1258b5e854b298452f8134854338dc72640318062) (ReplayFast.packedGroup 6 0x227c116815317e103e61ec80f908390a7e14f8406878715fc1e18bf68aff286c5fc457d97de173c2bc457b806e0faa056c0b1015a1a5a2bccbef0c5a09622bbc5130a2115d636c86d7180d0336299851080fb025403e40c5818a03341e24239973e08e2063c9c30a562734063813c8adb2e9c31689c28a4309c480d44b785a20b2c2ab433986720baa065c0cb017e0f1213bd005202d0606741884f1d0905b625b81518a42104a06ec16d02a20602020c04104762fc2020c56d00821084115875f09e22c7c11783a304ee095c06e427794662fbc2ec849b0c4609da2a0cf2d1e8106d671881b51c6503762b684f1074628cc0208ba701ba15042ba842104762fc22bac4c7163e126c29585d1027915062a08421098e2c7c269453d830e14f229cc5390a66151a2b9c9d70c4627222b6c3b917ed15760ea81e4814b0d4439080a48ab738c43e88e328ab3396473040fd8e2a1ed407e88408a9f2d345a48aea89a71c5441f80fd0f6912ce74188511d0903ce41e80f3106d08e658d800880d7093c130823e80832fdc1dc852d07460e7c16882cb17e6155c0358ba70006151c5be82e716f62fe45fd829506d20094043813300820b041f1406b97e628cc1dc8ba70a8e134c5be82e716f618b45fc8bfb17de0a541ea83cb0a9e0da41b884b3096e00940998041008e0f8c03582391809155e0e081c3026508e611c8551849e08b22a7c2b516fa0b9c0208369004a04ca2a6c94f195625422a5c23b02a608b22a4cf751ef9119e71887c91c65037631289c901ba20f211fc46908cd08e611f823918090d665d3862d06b203cc41e454796ca33245b145458e422c641a880a5814a1ed229dc8450a75150e2ec8bee8957211c255454184762fc229fc25f09b606aa29ec1350dea0f7a29dc84b180d14d67c98fa48a63023404480a7060d14be77382971dd1015602a840a8a5b0ee41cf82d105960d4a295c8fb139a04944aa45278a46080c4e4406380c63012292c8fb12a9148e643862509c5147e1da839e8a3b18ac41b451596320d42282cff92012406a27fc907162e25520dcc1b90275119e2338c0489f308ec15741d1838a135464381d089ef212409e44598e46116227ac849082113ce12b8bee89e30e8c62d839e89df398473b44ed89d232ac275c5d1163e2542274c5d1163e253a123c60d07a5086e5f7862d1392086c12383d689a7134c273c849107913964248625107913865f78a3109c1138e101813d11f62732270cbef0c5a17641e644df8c120f4a26bc229187608ba26ac715108e20fa269c21b107a211c09e44d197de1b3431183d6898f1d7c1ab8bf083a31c540e844c58e4218b45d8883685cf2e441738bf8897b25944b08c0689631b34307869c852f068414b8bf8895b2fdc257803f05d912ae38c883e894b071421b44a397e2063c61781948943188436686ca893f2c841a8415b82b604ca24dc94b129e044c183449787ea0fcc09944958eb62c7c575444f8e02106a225c6211092210464b883c888f0b9c28d8b6487f32a5c54c813c87270fe41c9440b806605541f5440997ee00dc22241b188161024099418b831630e40c641ad835a06c409d444597ee0a5425d82ec8877146c288436d97f20b9c5bd8bfb17f207d41d8836c886f095411d815304690b9e173852317f510d65f8803d03620642219c65d07a510c652c842f9202105a0d0c1a117ed10b67f9900686f33fcc80141e99fca3f040f443779f3e3eba003c0071f210cf67bc8f8a86773d4c7b443359e523cf20f3c1e706750cce7448e9c86473a24751421f9cba39ca0f8ce5d1cf1075e0eb8e4c83bf384471441d99c22388a0d2c007088e3e32003c007088a3dea003c00708763daa003c00706ee3d52003c007067a3cfa003c1df034a07640038eee83bf0ccc79541a583be069421b8eb483bf077c21a8e9e83bf077c2198e8a83bf077c2188e7483bf077c2178e5e83bf075c2168e4e83af05840ef8e3882c305840eb8e248333050400981f1033105860dd81611c2500be007800d027e014410f802e80fb050404181c300f90a2619c895d12ce0cbc19142758f9206f41bc41ef931618240a087f30c5209d20b6c16d089d06060b68d9f03020cd46da41bb82da06ec0f78da084df0a241374347868e112a245d00f204112268069020890b403c80f4483a01a407a23fcfeb1ffd11f67f58ffc88f73ee40f644799f2e3eaa23bcf991f5111d67cb8fa888e73dc47c344719e923d7a235cf4b1ebd11967a48f6088c73d2c7b0446183c63cd20cdcea90335117e755819a88bb3a0474a445b9cfe3a5222bce811d2d115672a8e688017002c72244538016390a227cd9f037505b6227816d1af1113e6ba8d8a832f41c40cb41e5a0de065a0eed07120e9075683790748307060c71641a3830638aa005c183001638ba0c2c1a31c29060e22781d503ca07740c281831bb9113e0d18e18889b068c70b4197a0e6065a135d06504d509be82a826e8897414c137438da0a20e32224d04f07190a268178288868f40b41444337a0520d1a196d025065907b67e381ec83d73f140f5427d9f8609f419b8fce84fb09f47ed44479eee11167b3843b9ea20dde79d833d86663c9a0f1cef503c5078677981e083b73bc40ed433b9dda0762199c00706760cf477583331df90cf619e8f0a86770cec78c419b9d76))) (q (q (ReplayFast.packedGroup 6 0x3012305c60b07a51ac6603884b170a1072357c9c3196a2712356ca0505a60e7a355ca330739007e5fb83b1052a007a0dace0d03be2fc471d8e3d036a387c0ec46a984760a1e143822c8d4f1014352c3bb17ed14de16285368d470e24350c0f9027912ae5d287e7095613dc41f469b82f21eb21a8c5d906a11a4e457864f07ad1a46131825510791a365e48189115e193c43e445d88ba05ea344c8e9053515e61db8c048a6f0ec41d34351916e0d4223fcbef146215e222ec04317ed115e22e84571d063a1473d8c471cd90ae65fd8b7b057107b66cc8d7301b9076e0f6847e835306a40ed452f8306390223fc53708fd09f629b8ffa83c709f47cf8fb283c3078429781e31e6d1a1e0f08f328abf0784798427d84fa157a33bc89f17e51796177867688c3021453382c308c2105a1eec3dd17f50db632785e483a3114c0e842d796fa0db2146c2d7067e0a3220cc41917e519964b886648c0f2c7430342e581160b92227c44f17e515fe443857e8a5b311429644c78eb6131a252c567094910c64c4843088671fb43068432833300340cc41d7809e075a27ac95d05f6259c27a4239945e08e20b6c3bf02d9077e22681de8d0b098c45782148443182c31582208d03098c12b85b28cff24bc49681348cfb2e8c5b4467b946628941d141eb9f6a07aa33cc5d90f5919de09a81790e361f8c334467584c6097458f81790ce7175c24d467192e22df4337c7e70b2119ae4b88ba71391199e4b886668cd31bec1ef45ed8ba617b22c5c58b0b01108e305842281ef03dc3d9458b9202162a333c1870cc9106637a8847083103360e280cc8ccb2df42fac7e70be918665f9861907b111f62dd817a81c70f441d440e197de038460f80e2865b0cb423e41d782aa026a0b0c16103ae0a840da8e1e87070e0c1c08bf88c93284c5fc46479f4219162af8fb104f903c607886d517dd190e3fb87f502690e0e7cd83831f3919066d78dad01e216f45f7463f9736163a1bbcf4d18be3d3a0f4c37703d118f6515863b8bb2253a292ca250a4918e65f78a2b079918de51586359426282a105c9070415064e5f88195183a064a319c3b117f118c641e8c9310750b9e1738bf28c5f1f9431584de8c03195430487e50c0118760ac815d0265186e58c817915d5186665082fc85a70b4c5fb461780ae04ea308ce6d070a39dc7464505866e14dc2824607917e002210dcb11163a0d72079c59301e6086a10cc62b0ffa0862302c981130a04d2300c9850c560f4a1b9ce9306e639b473b42db97460b6a2ffc3eb026512ce0c084b3027917f674185eb1d09047e08f8bf08bf714dc7fc45f98c2204f22fbc7f90beb2e9c5b545f38c16239c09a4297852e2fda2f8c7ef16fa2daa2d7cb7d07b111b648284168857098c41f4415954e1052128ca4d17462daa08ccbf30232045c1ec8b7b17f507ce08e846d0871047e08f842b17f504362b181f2813f027c0868250837f3ce47ac8f25066906f67188e33037a06fc09d42e38d9a0b8a2d6cbf7052a129c1764049831a01240c743c797de074c64183c6851f2fdc14782f48b5703b40778c0480b7016c09d44f5828e04f223dc4f5027906865fc8b7d0341118614b8bf685372fe414d840c865b16ac23d41e98b5e16ac0f441b7836e0cb213ec5ab04f911362d6844c83cf14bc0f341db8a5e076a0f0c52f03c106962978460830b16b40c241838b5a060a0bac1750a5e16b40d241d78b5a05d40eb41618b5a05d40b041bb8b5a05d40dd40dd8b5a05d406e445580161152003c5ad0a5e05d40034347836e0d1a137c1b704dd0cde0db833688ff16bc23f447d8b5e11f20f5c5ab03d507b62d58fbb03d9157e2d78fe68a6f16bc7f442698ca6195c09a41ab8a6e132c1ea82690abe06aa2f7c6530cae061a2f2c8870bc905960b28169026517b6326875d02f505c60b8817302650b965f7808d0b9a0b922f5c85f10b604f22f4c84902dd179e5f8823b02be06322f2c8b30eb621f22f1c97d12fe04d22f0cf4d05123d3a2efc5d91642252a2eec2cb05a204ca2e3c625138d13ae58f853109d517160ac83568b872e94390883e8b832f2424a45bf97f20ed413945bd9b5e1b546d645b98ad607ca1eeca4d07f20f72118c255046116de49385b5944a282a2d9c839194220da2d4c18915d5114e3f48bf2834728cc5128280801716b422981a31c3e16c42d4800a8347068c00545b1836a382a2d7cfe114d63f8a2d6cdd10b5a37446e9811f17e116b65fd842b1ba506de58f903a82eb2fc45fb81b7008605d2297c52f17ed16ae7df83c31f7916a60c281828b4f197c31383d28b4b09742a545a382be1686266849c8b3f28ac2c5459d82ba026a05cc0bb01720f3205fcbf310920e1c05f883c8b372e9452e8b6a8b3304d40bc86630ba605ea2a2c65f0cc604d228ec5450e4214740bc45978bae0a8a028c051013516565e38a5316d50a8e203829f05462c7c4a5409b80660faa04cc09b01320f322c9c3d701460f322c8cba70a8d139e31084e68b1f1b443698c0683432fe40d0861505750a6e63f829a8b1b049408d840c889f0c5463e844e8b172c7c2ec817909351626267849c80df2fec1f1840300de08fa2c3c6270845113e5f98847089d0c565f988470e020c522c2c9071521160e25d8bf0851b0a3414f4581963e17644a5453d826a05e4387853c8aff) (ReplayFast.packedGroup 6 0x15e61e583ad074107e65fb83b10e7a07e20b3cb8d02cd14c629884e888f71b6c29180bb840611ea04fc491091e1aac5f98559171a18542cb848d164a0e1c05d848f164a2ba4188809f06161d0c2e8869e81771a8c2bc80bb12de07f40bc872a8af31b6c02085790d411cae04e849a8d47280c32a86590b6a179234fc3a70f6202ac34b45978786284c1cf42ef8ab21aac177813f1252165c1a945598eae1c6c2ac46378af62fda177c1fd0bc60b0c17745e38c56182a177c5e505de16d22e5c3c314260e82217c8e714aa10ba2dac8e7085d15de573875d0eae178c5b5452f92da16d21eecbfb0116023c38083dc899b239c4818416895b1a242fc447d8f921f4409e443191ce10c21e7c2e305ca173464283ce88d319fc5148a0a8873172c0c4847d026902861d3869f014202ac3d843a7814602bc3d842f196fa2fca0a7cbc7029b249431b4045808a2fcc338411185fe0e8202fc7e7174a151a022c52f17ee053c24884ad0222114c5f9850f038a2df427e84cd0996130c24684870926123c4b886ab174e1b6c17880450cee2274449822d04c6074411c84e5027a13b42e8896312be1cac603814d00bd01165f9861516fa0f64350811f09da174421c86a30e5611a41d3403180620112178cadf15ca17d2088c4cb09861334297848d090e1244249848f164a2fdc0a784d7045601345f9867716fa18542bb84fb03e604442478491090e123426184cb0a5e2fdc0a784930456135c0268577131a2fcc5be8adf15ca17d2088c7e70c3203e408f82f108720444103457780be14a42bb474f8caa18ba355ca250d55161e3f285868e9b22ac603424d92ba04f211bc237049a08b2395c2370aa208b4131847e8af302b4274405f97ee15e460282f500be0ea20a7c23d029d154611b855088bb241c22e472797e63d347a785e1097a211c5c2841a8d5f2124423853b12b604f222eca310c5a2ec435744498bae11720a7c517029d1106224827a874f2fdc1d3857905e90e9e03283a68223110408843a78af2301402f83a68a27144c28b8c048a5f14bc2f78bc917e61992384c2c3086114be5f988870fde2f243ad887d11590e66393870882c31c9c6b9816086770e6419d4473873211ca13fc39904fd05d61cc87271ae614bc0ba40dd9ae60372150c72705411156393845480171c9c0058e551cd5001e1cc87271ae614bc003426b8e5609aa13dc72b04f51d2e1cc8f6c8e931c9c72947478e4e39423a2c3991edd16d649285b4883f28c42ea894a881f05bc20f411b815a080c09e811b081d0bc65fb803705e20a242bd85db0a99011602283ea8e8703e410247418ba61a6a124c1fb04911cfe1e8839c8e7b00dc17644f7908e13da017c037005d1cee08b83fc8d9300dc017441f883a107c17386c88dc302843704739806e013a39bc11f07b1160651885808b6b284c5e7865b0b69019e5e7865b10f9018e1f280630806019c1f244ad97ee0ee425644378aae10da39ac5d9057a126a399c5d9163e1ec2191c21f064606a20c6cbf1007e0632398cc5505d506365f88117005b12ec0c64021805a008430b472f97ee12ec175472d86ee3ce2395d05f176641821cccf6307323d8c4ba8f6487332fe41a28f648493202c1cc869901520922394c3d904921072393ce4708a63922392c3b9073d09b61dc826c8dfb01d42eb86fc884f15ac213426d86c20e7c2788a3305a609b2282cfa50a091c7e2fd900882c72484493813482b7058c0ad4713942626c2388c3350e1f0ccc0f3470d97f60a54386404380862fc20b6c23d02d91c3628d83e88e170a541f347099ae62fc40de864102c11c1e12b84d68e0b095c0af823b0aca08d2381c3d107411bfe4e38cb91389181609a8605082d1bf6161854c8c6726344c189710c660e920ddcd7303751bee2af8f448a0b07ac28245bd8fd61fb409a41bb837603742de8d9a8be72bcc6598af0857f2fe414d85f3057d1be633b88690455131645b84c48af30eb42bc46f79e9a0bec7a745fd9eb60c947a68f4f0dae3cb44ae85fd0deb06a47468ea08de73d3427a8f4e8a0f143c283822a8dcf1b9c5af435b97f60fc41ad46f18e422a42377c5dd08111a861c386a08d472fcc3f38a1316fa185405686a28ddb045c201402b86d200ac1b846e997f218543744137826e04420d4c52f0351079e29781e6838f14bc0e3445f8a5e117a0cdc52f03351bae5fd851b07e20fa2374cbf916fa0aea373cca316d118de3288636898313045fb46e1883a0f6434b80a304910c2e5fb834107620c2a027c04f07d5146628c84128dbb2df44b88b628cd3193c443887c80f3021403c85d90d35156652b866886e73a441b983850ab110ae1168287085517ae2f58bf289a72ec431586ae81fb03f464384d28ce7249c33946db91f6274c14c46d98bb222cc07346d79e9a259c7a744e189c222dc5f746d5924e175c4a546d38ba2259c4a646cd88864002364c403023d15ce2b984e28bf317e45fc404b80960fa22fcc5f904091a265fc89d30d111b1e3f887f302691b1629884ec8d8716545fd46c18e3e0f7a2cdc7e70b351afe4c68b5e8d7b0b9c28d8b66898313045f8452f9d5e19dc75641838a5e060c35d8e268307060c71f46bb9c6238cc6208e1e8d732fcc3f78b7d0c2a047c44383d88d6f0d0428f46b594a62fea32ec65d0cc204d2359c1b3035e)) (q (ReplayFast.packedGroup 6 0x7541bc81e481471d7c0ac815d01fa081c1b08a330a4e14c42e882d3061624a43d687b10b2e1c6c3e782b7057d02865f885670432028c5f784dd116e2fdc162876901422fca10ccbc70861028e2188bc917ee159c1e885450a6e13741628b2517e21c1c18c846909ae0eec0a1815904c608ac33b8bf3171a185415d861911ce047c38083fd095a1c8c051869d013b086404e4545978e10c2118c15304610fae2a284e083af075c1cf43558bba17fc1a583a885ff2fdc1dc82fe860b08ec1698311124a0d2c1a683a10c3a0d5410a83eb04c6176c069847e85ff0b1417982ff060a0ea42ce876082930c4c0a4443197e6294c3324317924610c20b3cbf30fd6059a172c31705ca14dc050465397de176445b847e8c1b2fcc72b83850d3d0de613d81b7202e40641388fef06f103b60768bfa8a2f145c5fd41498dc605222fcc08f011217e20fcc65303f109d613a8e308ba7187410a4595974e165223ece3108fa38ca18ccbf706322fcc5e38a6b0cc90c6616285670a160c641ce40a1971a2c9430a83bb0576239c28a850502f2179418685d30142039c25644698ace00bc1fdc3d107af081c1b043bb97ee0eec33a85ca85cb14542a9846917862ef431686511452096417283d70ba61b44306876713a60d7410184f70f8e1c54554870107f5044608882f28ceb0bfc179429f86960a7a32bc1cd06a6081c14f424997f2201c12444398cae01cc21c445f80ee01cc33a42679426099a0f0c45f03c1066e0cd81e0834b117c0d2426b833606920eec26b03b9075613581d488e71d1423946938e8a3e0a33fc7451f01060e0c18748838f3a9c0e345b59c7a1d1a08dc11b17f1166633f85988a7b1b1c29e41ff8ec607fa0a7c979029d133652784cc8b5725bc2da45a7838a1c122c3c0730df915663498bee88c301ec230455392f6169a122c553048914563f185588a0b18242c3448188a61be2146c3f3051900be0ae802e875f3e4c28241ff8bae22b428a40ef838a0eba076c0ed01de16ac0ff851309020ef23b8c341076a13c23b7cfa51f123e4a39cc54d09fe176c51980da82ab0b440aa416782ce2fca0e4c1c903961772123c62b048d0ce601e833882ab055439c476d915a1f8443e42678776099c2e5476b9f123e3a1e7cbef011a0f3a3b4c341033d1d9e30a8b8d11ce26c420683410b2d1d965c6868886cb071412b8364883f241c20f46298caa196409a44238c52108a214c71d08510b6616282d88ec30d341a5861d06a91d6612b81c509ad1d3e3a785e48a6f0d0429b472b8ace1caa377c2c30ddd11a6509865108d11d5649286ee8e9713dc41d472b838a1c1a377c9070b0116ce5d8862d116e1c842d941b5836a1d1a358cf590e951a6e40f887c8a2f08fc28b43af8c3a0eba0c6cbf1047605640c6406d870a3a32034c06d00d230121d2c3b10749182e5f88bf7097608ec3a1818d0bb90e36135838c80f322dc03c406580ca0baa28bc513077912f6497892d0bc910ee44984bc87d32fdc2b3843b076207340e786ef06a50ef65fd83e9185e0f8a122c4b90a2e09121bbc25d046909161de8245082507fe5fd80ed01de0ddc0ff442b8c1604d204ec135013a1a6a20cc41902690cce3588bf2815f10ac33b841c814702bc05187ae84f3229c13c432f8c3a08aa121c9250e6d06be0d7824283cf09f4804414592ba0cbc0f381450aba0cca1cccd851c1a1cac1508005073109367a68f4f0dae09323a9c1791206177a34cc00106a90f1e2e783c6815302a434c4377823a018a0f6c1ed037613e46c2402d97e208ec01641bf8e960ddc0df40798e3601e2016cbf1007e00b20d3c1a71c3d1d4675281c68e872fdc01f84ea8047008c30b473d9c761d1a39bcaef19822baa35ac4c109761ad4579472b9b0a38345f882a102c2119c194432182b204da147c321051d09d613a8e328c1b17942d3c60d0b4d1c467ab874a8b4f1f942d34679916619e22aec2a1043d0e362ae81b704f70e3413d46a38e220cea10bc179042d1a7e10f870e8b9b3d5c3a58f7c837b17343d741459c6238cc0de814508f91a5e5bc8b6a83533a840d442f397ee0bd460e82f28a4b257429242438486063a336c65d026a178e2ea817a83af075c103459b96fa166a2e3cb8b170a301a2d0c135086718a4219458994ba2f245d185f08aef0cd419d45738fc61f9409a44eb97ee0ee417644e387420a04353441f8586107a026c229009a08aa249c0af0d2d0f165f785d9191228c41e2864b0b150f1631183c4808b01145f8449182ea0e040f4448f9e9a12f47a7448d89fa100a1efc71b07bd11ee518857287130fa41f282e70e6d0bbe47f829c841b275c2e341f98fee178a04fc5e517e501164b8869f008a2fec5bc85910b122fcc30a848f09261a7c0228bfb16f2113c2d086a314a612342488b25174e2dac2bb8ae5013e19dc1158507045a0bbc35582630cda14c423d409f891e1244249869f008a2fec5bc8ba70b2a294c5b58ae50b1215dc5f98615089e16843518487164a0e2404f823b09d6098c114820d0a1e165c35581f909c6046c276409f97e6294c24684910926123c1158507045a0bbc131809e89d71cac5198cab0346172c27582048e5714c42714589891e124c246848709221622054c0a90d3916862478493091a121c24885a08d472de45298bc9174e2daa34fc7e717e5) (ReplayFast.packedGroup 6 0x5545fd84bb07e2135c2bf835307120d2c165843f04b50a2633b861507b10a0e443876c80c725c4031427b8ace14b41ab422f839e135a0dbc9590d5d065e1dc839e8303073c0e683530bba101a0a2c26309ad033e0d480bf9cc21842031cbf1017e018c0038bfb09762fda05fc67117e50196480858080c7018c032867117e50196003828280c701141178e0d030a387c7138e6d0306002c5f882f10302001c0328bf31cae36141c28e650376116c73d81d91d2216d47308611038e07841448e9903521a1c7928f2d064a3d1c231847306363dcc33f8bf105e22fcc144831b1ee62fdc5fd827105663fc42b390231f5a0e043298f8908ea0cb47c98fa503d617ec24281451e72136418780bf019e11a42bc84d7076e045c1278062828b3c945fb8bf105e22fcc1448e990c2a1f9c72b8ff117f60e040a28f7d1f1e3e843228ff52016148419b826f03aa09ec0db9017200a10b480086cd03d213142cd83e507120cf46cd8bc11776047c44983990e4e065c2bb431b97ee2fec3758341087e10f418d83e885131d6c5e482890bed0bfe3ad8bc90b820a2644385ef0ed906063388bf2828b2fdc7368f410e2205140c085e082cf07d40b3422f97e618045098bc70cce19642db41dd915a1d6c03341a788de1baa0cbce6d0c1903b62a1863881671884420407f83ba065a038c4e90ba202ca032c00717e22fec1f882b3164a159c122828904762fdc3a182ff05a20b2c01f83b9031a17741a981a700ca0bac117824f00e2145c076832b0662032403f813a85132fc4592875b115a2fdc3a182c505a61b145f8800717f601141f88bf30e862fdc162833b05660b4c59283b9007e0bac1448587040617045d381870a4e18ac1d343bb93920e9e65589c680cf221c033438786a6028a19ac2df06690de65fd8117091a1cea18ac31517e50dde30a8887081d0cee45687e104f10cd61a98356800f0114003432f920e28c42ef431981160f3a18bc0990bc5072e0e58362862b185444380f884f31c544238278860b1f3c3d742e5990e2102059c0b30f650afe30a88870c3101b60f8806c856f17444b3854c83cb239c23641d583aa0792151c6c907f50a7e150821f0d4505167928bf70e221ac47a68f4f028a0cd213ec3a7027909e64208c8709a9083630881a883c72fbc3168a31013219b20d8ccab0419066630986250821044616280e281cf102c10440d394aa16aa067cbf7058a0442051c23b02a60dda032cbf7096a0192003c4311792001a050c0dd03b1001e3298bf10ace001c5fb83b9007e2c9405181cf039a2fcc2ee874309820c14067842f14d6142457880a10a59033e0e681cf0bba2fcc11d83b9007e0c1421780cf0696081c30e85ff027e08543a780d30741033e5f9852d0cf61d3c09f85d705460d4a051cbf1000e13e42b382ff04762fdc1dc8431164a0d5c26b80bb098e057413183110cf610bc29881e314d606c459e814117e6179422f862513ae2fcc4248263098e0504188842f0bca175c07380a30c2a0e8c067841103321a2c25641e3800e159c5f8823b0176135c131831108622d5c5bc85950081069e5f78a3104760d5c26b842101761d7c13183110bb2126c1e282bc814318040bc409f9eb619fa003c431000e2efc5e2809f08a607e45f98b8d0c2a221c05041758682059e1d8839e800f027c0b3856720462c942188e990ca614342298bf3171a113c30a8bf7039a073c2ee8bf1000e055412e8353040e15fc20386ab0b2e0e1c36d8909027a02b4370894c800f2fcc2298515000e366c51884230bb222dc161858b085e0c3425040079e723c940e28bf31cae38346c281bb03be387c0ec85b51cc218440d48f2d1e820e140c281831cca39b473d8e910ea2157c005845b04d63d142318e770bfa11cc2298b8d089e18545fb81cd039e17741c08399043e1c3c19a86b10d2611dc5a8850f0b2a2f045dd8b49062e1aac1cf8fad0ed2149c36d8f890d4e3dcc2ad86d706523e4c4e88f7d000e12440ba8fa51f42078c0f5827d1fee076c805848b04324004390851d04f216120b3cbf7013e07340e785dd17e6159c5f884dd017e2fbc18c88b7053e0d4c30e82e50af502fe5fb81cd039e17745f88319005e195a05dc34b069a0cba04fc09f0862159c5f98615171a2fbc3168a31017622bc2ac88870fc215f436d872881772fc45f78bf3171a18b45188b571692113c05b88fb13a6273a05bc61517de18b417180bb17de28c42be826309ad027e218809f178a2efc0fc8bf3171a185444387e10141028e5f98615171a28244fd8a050c0210bc0bc874f0be619cc2eb884913ae1894208817b0e261a0c53c861881430c540b3841d05862114217813508721a8410188fb11d226c450b83330d5e105204fc0a11e7238346c281bb03be3c945fb843107022c948118567030a060c0058bf11d321c1c73684d704c6069c12e81d90b6a399c22b8e7b04d60dcc3a8855f1e8a118c5ab8b790b2a2f045dd8b49062e3eb47c480a3045619dc5f98e57089e02fc30a8e61049a18447ad81a908e63cb423a8f410e221a4c7c98fa503d6076c15b834107620c2c33d845f0a4e027c276862f016e02b44ca866a856f2fcc30a83851cae39b41c08f730eca3df43508f8f0ab614747d082a12002191410f827d0e1e402419a848b06760cf40f482199fee401480e833704de)))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c029871b058607f409a8901129628cc50f8a2f061e138a05ec1b5017e01b470680671c3e076406b8d9b0732003c45681a9017a2fda06bc1b500da38340338e1f03b20a845f88b1f01ae06d405f88ad0351035e06b811505a22fda08ac35305962fda06bc0bf17e638c471987d3001e04541a98567027e035c1a08bf9023a0a8c5fb40d781ae0e7208ec41f0bb201e408e40d781ae18da08ac75b115a114c008834b0c5a31141cf83c302c2221c334864f09622efc5e2873f073a11f451985d911f61b2c08a863f138905861048bf6829f107c08ec2c3041d003e007801706a503d616f82e106a5019e03381b5017e22b40d48bf1044a07345fb815507ad019e0da80bf00da071458f8e0d17e2019c51981b5017e1d6c45684530c9e2fcc3348bbf178a0f44316833b0bb21b2c17188fb022a25344e2895b0c7d019e6cd80671b5a05846c288ad035207345fb8155017903c647d811512960a641a78310817b081c296406797e606d405f806d0eb6114c4568067067638345f881cf044a073410980bd17e21b7c07a80f10dca04f400281ad02762fdc0aa85dd0326059c08f811d17f2053c5fd40bd9b5e05846c280bd03ae17745fb41a98eb6114c0338bf281872fc40158369035a030c0c740bf9d3202fc0d4432392da18d2036cbf31cae01b40e28322829f2e340a74231838a08c2066c3f1019914765d1897116d509063f38bf2841f28c4120820e813301dc5f788b70b3228a404c4243963e090a28bce7b1d21141658c86f08317047c0c54291852213042828bf6814f029c4aa41c79792071a289c13d09ee189442145118c02062403345058e621412284c3810a911416260829105d90f9e08e83e689e7061c57544df8982129c57944dd85ce146c17242bd97ee0f0401f844484fb129c022849c82f724bc0bd41d38db209f2058c2bd03a602c409e44db97de176406844d997f60fc411f83e0833313dc1018199027913461a98510817f07145f98e57017d132625d8bf0898b04d4480860485bb1c6c45684f705b90fd60ae86a887cb2fec08b83f507c912ce52984b289732fcc5be8615083912d613188ad04590f4e10188fb12da0f4a191ce6d070a0c8a259cb7b05c90a4e142829282d70b3c0b544ad859e1c921c9c13307261cea1e6cbef04c618b41e6449f94ba2c5c575420b858a082a248ca5d162e16a2246cba30cfa328c5af448b84c6097424f40998c5a02620d8c62513ae2e9c4b881b10cd511de5d3847681a7248c069447792e2294c34b429397f604ec160829288d30b9c28d86c2866b2fdc16783348087010c5fb446597ee0b54204445b82c22fc2227c4cb047d10fe353829705d9023e5fc8089011e080c4b8840c81b7176c2ec84f301b510f633b8887045510e60c181851c190afe16282be88671fe434641e380f6078a05dcc63017510c64c18594885f01dc21c43838fde0e0a1ecc07307b10f160af83c4848f25cc12341dd8fc20772216c0930bf1108e25786b4869325c42c442e596ce32ec5b041258692049216ec2e5107d015616e805483f325cc0fc441f92e610ca0dcc1b91f3510665fb83b1081110562b182cf02e90a9e03b808517460a9a209c99109bd0ad61738b7d056a2fe4633870a86b7180c1ad418b83162fc21d5c1470755103e5d189cc8817102c5fb438397920db212ccbef04b2188c183429385260ef20dccf9d070606e2205c97117f2260c811898d0b71101e5f98b7b089d0fee5fd83ef047e089a1f4cbf9076a020c1b443d9962e107a148cbf1007e2fda0e5cb7b16c5049604181ca822b0454092894c843b2fec09d829104390f4e512829884cb289412041f78b5e2fca09cc13904ca07da1e7c6ed17f50166015805884a32dec4c18250878b1d7c58c85f2855b08ec15643739cc239f41b943b78476174a1d3ca25124a241c4a541af835e2fc21bcc8af06b10dde5188623139d0d6e30f83d2866b2fdc1d885ac82a312e40a8433186821afa195c2570aae135a192c4af0b450bbe51983d109a1012e025840285b709fc23a42bf8772081c07141e5949e0792159c20305de04f20b5c16b0ad6127213bc97105b50926800827104ed083e0fe85a083c7083c23641c794a617da036ce571cc201b45f9414f857e2fca072cf3908e211947a68f4f0dae3d144ae855f096602de74681c680c729ac5754007800e0acc5f9400792e22fc403180e5000e2fec25d8bf680c725c407280b7000e2fdc0a78bf101ca018c5fb81e30e860b2c168838683c702dc5f88bf30e860b4c5f7843303c5053e5f987e117f60fc40a78849108e185444381f916fa2f2433286b904b618645338a690bde0d6c20189290872092427d813d078619ec36d41e397de22bc5e4866504b6299c534876303c5096e5e48666829f0ddc5f940e58ce22fca05bc0b70ace19c45f940b792e2053c5fb8bf100c62fcc338800717f612ec1f88615186a054c3f3837904b62fbc2828a3101ca143c10380bb0ada1b6c09f86771202106405b414f92da2fdc5f98bf100c619c400387e7029e185412d8bee86372d6c5aa8aea861f2e2c199423785c20cd2072c06317de28c45f98615000e136c264856717e2054c11b830f075a0e7c36d82d105960d4c26b8421016e1f9c5d382630cee0392187cbfb09760fc42b385130a2e0edc11e84128567159c338425b84ba) (ReplayFast.packedGroup 6 0x3cbc7a081be81133a140518e8280370224045824c8033006400d822885633c940c842518fde0942059c84901650a4e5fb803f07820a5415e8c550e5d09f6155817c82af133c2008156819f395c067415782ae0962050ce27014109465e484b282731fbc5e68250802f2fe41d88138802b005c00a85dd02cd089601582928427007c30b82f284132dec21841f3852a146c01541c997ee0b1409b41919e5a06420d6c1250411067e4b7822482732fe414a851b02fa00ac09c419b942e0cca0c8c2e1039106261ff83ce82fb2fe414a851b06e104ce512819e822329ac3af849915d503664b88b6a81230d041d8811080bb0a5417b4057962e0e9a026c2a31cb20dca01bc13503121b02018cb1517560f6a011c567035900365fb800d052a2fe44b8890108c100361588bf90a360d041d8836906e200ac16785630002248c1cf8401094e2fc40af81d9017e158c167817d0762146c1a08023001a00945f984d10752084c294805d009a0362011c401094e2fc40af81d90ac60b3c0f9803717e2057c253856305f6008c02b819b02762fbc5f98031007a1f9c13e81330232064201bc2f7006e0d4c268845101210ac6253840117e201140af81d880b32fdc5fd8bf90a360ec402c427d86a610f2084c3c307620aea083c2b1052e10045908a631206158c5d2872115222fdc13e8a63174a1c8459089031522042408384cd15322fe41ba841484fb2fec1a88bf9059e09f40af8bf086a30a5c2648a75034d0ac64c4822484eb087c2ae864104e9096625781d884531bdc5fb421d837638320fece1f06a9072604f8351038f1cb47a041bb83761cf42da86bb00cd06b612e822883170ac410e412584b22f2412c875b024904e60fe81ac824b2fcc5f8803f04b217740e482d1040e050416782c505a6049412c88b317e609643f78668824b2fbc0928363012a2fe40be897116fa0ddc5f987ef17e214cc09c81c7109a2fec20e841b0976062a1bbcb1f092a061c2eb85870b1a06c44568306831719dc0c5425997e207241658567098e0b1458f82d1040e0ee433d82d3086e1cac26b8bef04c616042ec863b022609621baca25018d0dbe5fc82950a360fa2050c73d0b6202820dbc24b091903760db84f680b70f8462783e280971c34025805a8143037439e85b50d7602821aac2bf1c4e16d470680a081eb115407a418580160ad422b82a30309094e1298bf286a33d7433f430f9eba1a4a17ccf5d08e50b8e7ad8692817b1a1c05e42e18d0e3d1a16ec55f01790b5621c8e668307060c73242b58306399a005c183001507c622d81f0843f116c10f41df88b6398a0ddc1bb03bd06a60dd844c81bb03740ef413783522fda042c61d026d01b6042806c82c7058c262428f8fd60b72135c2b517f508de62e8236844b297c11241ed92f207b2071c2c501c5091e1478bf6812f025c1e941e384ba0f320b9c075085d01de03b81e280630b540b98030817f0efc05f41e580ea0f620e9c96f03c906d63f282468147022c0e94035806a159c0518387069614b20b4cf2502d106964c5862e83372c7c31e40f588ae03d208ac23b022906163a8819a81eb03d40cd416997e605a41358e99034a38340c281831cae39941b981b501ba0e0c6cd42df8eb6090a0b4ce0d030a060c00584571cae3992027c141030d00d601a816905a2013a15fc0dd08990a8e73683850a2d0a86074808701910a263f08bc906d90a0e483840e84a70a2411541f797e618540fb40c193ae03041dd4225924611b2111c3b9059e0e82063c0a7018d01665fd8bf717f20a541a0805882b70b3c104409182b60e4a040c08101220d0c0e183ec83c7021412581e2814f029c4a541bf837e1c420cfc925130e0d043248a0a8027004c00681f5033d038e1dc80e2842b110c1b34213979a196c3ad8282841f2fe44b881a081db2fbc32f862701d907f61bd83750d6507b65e3859a83b30b3c2b1849c826f155c09b813283af2e9c1298b5e80d336bc6d686410dbe1bca030c36906de018403441d3812e17aa0d4cbfb09762fe414a83cf076210640fa805882c32fe40b0804480cb0b0c03241978bda13ca028c5d900a1058614b82ba823b0ee41628702822b057c14340f586e61d42078c9d706ed036626184cb1809035e1d581b881ab241c59086d4817f08f42aa84bf0a3102f6231846b0e5a3d12007c00f0ca501b6515890302c6252a023cb2106a1003e00780471b0a06ec0da8223017d019e0dd81d8808f003c5f8815d06a6003c5f88067008e081c05e8c45062201b205ec00f036a088c05f406d81ba366c000875f163e17640a982f9061a28c42ec88b70942126a033c00f008e2fc40ae8223017e06d40dd8d85188a0afc5fb400f801e2fca029c62d00a328c4365400f988a014406e8d9b116e014406e8d9b001e01440298bf6801f28c45fb8bf1163e014406e8d9b03763614033800f07a2193c2ec862d0d9612843ad80f103a5003e1dc800f00da0d341a085dd17f214bc1d0406d83520d82033c1cd039e08ec10a80d901aa2fdc1dc803f06a9014e5f881ed03763614229815506a600041a582cb0a22065a028cb1f1c1a2fc40da806d017e019c70f81d905422fcc06b8d9b073202f402882d3017e2fcc07a82fe80a3311409f8887115a38c471987d30f9a156c2338453013601442ed81dd0d6e2fe430a81f90406)) (q (ReplayFast.packedGroup 6 0x39e8118f2501cd00b65fd84bb052a0b141e8863305c600b20e4cb1f0fce2e9c37382e51312262c0bc835f09be0f7c0d9c11f03bd053658f8bf30fce2e9c5fb8bf917f60a541d88983029a18042238a6b14ce06cc2c18bf1039207c4114858683e31f9c5d38bfb17f2260c2238137072e07c2179cbf309660902059c98d130616e2049c0b3012604f2177c2c70649028e5e480a283171c645d88a99162e292c2c240d9978e062c06c42cd8c1e17a2070cbfb1fe209c407042ad97462dec12f824b0a8d0aa6229840681b32df45e38ba701b10a7625483ef0b450a065e384b284f7061c0a641918fce170c28288450551006637d8f751e5a064400c4275963e176451882f684bf1d5c214421984322fba00ccf41003104860f789050a79043e090810f053905461d9823d02a1096e31288490c6108c65bd8b1f0a2a294c2c3824b0be905963b5825a80470d2c1a68165004504ce5e78132818f28cc1e880c6844b07d41d883a8843f20044c58b5e84331b3c1e3402d83ea0bca00cc02d061e0062107c3d105e5075e4b8867c8017060c005403d864e00f20e3c3d1050100b60e38249062e00b4284853483870f241d041bd85de099a049c7d10379017670f8d8517e238340338092807b00f402e40939c1a024a044cf390ea21bec158809f0dea02242f0418b924a2894110818b030d06ce0c381d6835f159c0ba40939b0a1574233821f04ea024c19440e98e6a2fba029d00100a501861e582cc80ab0b3c3b4401984923dd401683171efa14d4388801901ad00b67c482491f1e096c18b401d974e00b2000c001003a2fec5298b7b00c21f9c172402d92e22d9200ec01d00aa09545f8823b02a608cc0e187e717ee182c0168295023e2fe4107869503ed018600e805504aa2fc42b8854a80ab0004338805500c201ec5fd406197f201841498bf080ab01845f88001035e01545fb8bf9076a1f9c01f82c509662e9c5fd84bb052a0174074830306fe18cc17141af803a2fc42b885a50ca501860008671035e018403d8bfa80c32fc45fc8061057906be5fc806100021f9c0d78bfb16f612cc2b8851f131a16420d7cbf917e2018415e418d831a1772030c0010ce2086400087e700c212cc5fd406197ee2fe41128bf10476054c01f84bb052a063425181af03662fe41e08561072a17740418061019108965f8801d0b4a194a10cc01d17e215c42d28bef0fce152c1318359174e13943168691109621145188bbb17820b4c58f831d11f615f409e41e396fa1f9c5d280d8829b2e9c0a6418f810204ea0c5c659064505ae5cf860681cf3ce47c480e6829b2f1c4c186e681e7260c5e38a5d0919039e79682b11e820924112832d1efa120c38882090032006c03f80d70665030e0f9807e80a7122410c4035a0460cda00bc53b0c6100065fb8035002e014c4b680010299014e02985670185000600e856917e2054c1ab856917e2007400b8053018600d40468a31055a05ac01a801d02a608ec34282ad039e0734229855312da15a4118803f0c5a28242ee861503c6164c07985db09ee17fc4208001167204d406f841a818700745f8823b02a600d413d8357069a1a140e685dd01ce176c23f40178ace030c00e8bf10a96097c00b807b17f505ae51886630baa078a061c01d0ace2fe41a0852d084208ec5f84053803a13e45f8403996fa2974363851c806b00745f784f917e1007600e852f006900a65fd84bb0315007601a801d17f22fc40c78bfb00a62fdc15e82bb05a20e6c21b401d806a28945fc8983076a1fbc5e68bef17e2063c5fd89250052007401c88870cb6054c5058bf7057a1a3c14a84bb086a05ac1cb8425018500a601a8925144a1fbc4c18bcd17de2fc45fc818f17f6196c4438a0b17ee0af43478391072e05ac01482c0868f129c1b343399f120892199c3af03e507560f981d484df3c9416e422584923e3c1968225090607ac104871f00fe406c1374317865a07ac241871f0412406c0ea826f866e07ca135c5fb0909096e7ca8fa684933e4c23c42259f263e9a005c00b08ad0826826834683e7413422041f1844a2fe201bc2a5006d04ce32d8132813307cc5fc407b8fce082203ac655082501b603d806c80e701cc03a809883bf2dec135405b80b62fea04bc1df03e10236046809682e724a40b942458ae21ab20efc1bb03bd05ae5fc8bfb0976055414a838901d32fe4535849709ba0d0c1f4407d868601f201acbf7031e2fec043818f17f600d43388bf917e206fc17f408787de133c0b5403597ee021c074841f115e18b4518803504b61d8c3308929062d00d601a8bf0806328bc5e288b50061038680d80e081d32fbc5fb803517e1038619b8ff504de09241c64087831e2fec5fc834117ee0dbc5f88bfb17ee0a5428d82bd09760912014cbef17f203a404380e1005216fa122c1890bb9063e19987e10411005e122823b02a62fe41a0803f0976005c0c7405d89760172199c25117e21294199825117ee00d45f8433380a62fba187c01b0e210bde480895680a728c432781ef0fde221c1bc8ba70c5a22bc21984e500a626245338901124604f44e78121082d0bce16283a4831306245fd40538b9e1b3c029416b894e05aa171c447079d071e17181c7061d0b863ad8b1f0e6d0aee165803f09760a2c275422986722fda0dfc2d30579028e3ad876c8117) (ReplayFast.packedGroup 6 0x1cfc7b98d850352395c0c182a31d321d4400782b10a6a002c0f0826f04fe11d47d681eb03b618545be840513aa07ec35581b1174e39b41c28b1f00360114029406782be0962022cbf912e22fcc5be861503f60684286850f0fce2fdc15781550cee060407c86a11212046c2e8894c80372fcc00d824d0d421354449889d1172123a011cbf900322fcc3f380d917ee008c280836107a20112011c045163e2fe400c807f17e61f9c06c8ba700d22df44b8861517ee0f4416282d900ea1cfc27185cb00460d341a5850b09f606845f884d7005e051430e824f04c20dac26a843d02860464101806f07fa02a406987230139011600c8bf900fe019c5fb82cf010e098c11c8bf30fce2e9c03484d504c2093c06c857908022df44b8861517e2057c257822b03b210f4129823d008a058420e811f052e28641338597108a10341ae8a3309f6080c4b184e909b22b94118408789ae2fc2033d0231b0a06a472b818317e601a4151800b17f201fc74c875103c21f9c06c81b11f123eb45d383811cda0e147b9826f04fe11d45f884d7028a097426a821d049a398410682b10a6a07ac0ed80539c3e3ce45fc838116fa25c47b990011b0a383403380531e721c447a08f251e59014e7be8f8f0c8e079c029848903d20cf407086891e4a11f414f407f97e61f9c5d38b7d12e218544438bc9062a07e42f8841d0cce17bc0b9876310fa080c40e83ba80d32fe400c81c504ae25c403484d717e101a65d38bf316fa1f9c30a81f9110e2f242f88667083a17bc3b1869a805b17742cb401d84d210aa00ccbf3005a00642b88bf90039006601685710032221c5fb825101462fec2f781c8805b00645e4807f00321d6c1288bfb17921fbc5fb8bf1005a01a42f78019110e028a03fcbf9003901a625d82e50716077c08b8060805b077400ccbf317e2194c016857117ee2f1c04380190e0e070425b806117f219c2030c41902cd006604382711b0a06a403f821d056a194c034802d178e3eb479c85711d3240045fb82a3030a020433887511fe23dd4137827f1cae3e24730820d003219c45fc816d076212ec811840b059e057c1f780610cde154424e844f068d00667928018810f19c403f8069005a15c43298bf717f602045e38707096e2dec5fc83b1073e2634337408196f62c7c2b88ba70fce19c428a866f04b62fe44c689891316092c1d8867b048a05e42eb849b1296324c47d89bd00e21d2a03fc65300d200b45e38cc90ae22fdc12e815302aa08b426b857f0aa21f9c11e80810976021c19584b7002a0a2c1f9857917f20bc44b8861503ee1b7429c80f900fe2fe430a8971163e2fdc53e868902120a6c04782f5027a26dc4da86d280ff0e2403f823e810f2fdc0348081010e408c1388d85035200b42b886531cae002c0c18bc71f5a33245e08bbb1e723a6480082a30ce21d447928bf91eea0784137801704fe3fc47c48019041a39840dd8e0c810301a401685710ca62f1c6648bc117762fec00b8bf90ce101fe1ea853e802f2dec3f3825d0afe135c5fb8155163e0ec400a832b05522e9c28a82cd0cde092c4c680b30eba24a42eb85870cf6252c5788313137a2be400b4075858a0eb40e1406980d219c45f94069805a15c45fb8bf9178e0b140e3865280bb2fec4c6834303ea19bc24b82e7079d01463f381ca805b00b45f9401d96fa1f9c00e404f887e1032016c02d0ce101361688418805b2fdc5fc82f317f62fcc0168a6b039100b65fb82f317f62fc425d8bf91c1a2c7c329802d04ae0a541d88e99050a022c5338a69009e02f40268bf717f612ec5fc829517e60ec40288074809b017416982cb05a212dc195808506420e3c04a8081009a036c160854d044e0bec397817f02ee08ca02ecfad204636140d481bb056a2fe45fb8e5706e61d447928f390df63dd407a82dd04fe2fec25d8285163e0a541388bf31fe20ec4800801f05da04dc0dc804305ce3e2423a832d0906082403f81f3066e406c38f81eb00ba022404f8069012e19bc6cd898b058605e40cb4075924a260c5128a6914ce18a45058a15163e2fec5fc82ed05ea04dc29282b705ce033c1738925163e0adc2928983144a282c50a875d00ea05e2067c449030e01d636380750c120d6c22389c1027a2e7c5ca8955087603e205ecbfb09760ec42b582cf03560b2419a815f08ca05442a88287044a05fc1e583fa81170bcc5fc8bf717f62fcc0e4405d803e06e43b7405185960b441cd832a809f12ec1d882c5051a091c01e818f08120212026c4bb052a0ec4114801f0b0e013c2ee402d9d3236140d480bd043a0ad4026875105e62fcc0c28e1f174e0e147368bfb04e23fc43298f7517f240045fb814d1f5a07245338a69019e19bc5bb8b7100a22e9c5fc82f317e61f9c5fd8bf70ca605340e48a6b005a2fc2028cf3904de09fc028866f14d60ec42b582cf094e16e4030834700260cfc0b8849d17e205442a8844e80a3408c70680671cae398410682b106723df4045870f0aba01747188e331b361f4c45b862d1462181c186858f00a100b6017802c819f3eb47f88f7517f23a644c680b3041e09bc13f80cf01cd07265d386e70166072205ecba705e62fcc3f38bf717f22fec1388ff10ca63dd474c90011b0a06a4043814d1f5a07245358bf11c1a05540dd8e57056a06140268e610ea2083405e827f005a))) (q (q (ReplayFast.packedGroup 6 0x2e8c5be897114ba147437381e5005900be001897114ba2d8a016c00b0006041c363401f80fe0b52005cbf30016007c0ee402b852a12ec3988444803f2fc4016800b00060d245fc8bf714ba2e8c3f78bc906620ec41288bfb0d7a0a540158371043e0a9c25d8bfb1792007c248401797f62fe40fc8003054a2ec43f08615110e2fdc2c283f108de03fc09685130406048c0cf8037023e016c1738017060100b60018bf70ace002c016876905a61d6c5e4849e805b002c001834917f1005e20e884500a5002e00b800301e61804016800b17ee00bc1528029006900be022801700062fdc079800b005a2fc4014802e808b2fc45fb80030016005c0798bfb052a12ec01ecbfb0e422c645d881a70b0900d651280d4805f180425e85150006292c3908b1901e62ec402b89070ace16142e885d70c0a2a5c1fc8a6f14e229cc27b860f078a1864240841a805b002c00b800301e62fc40168bef005e00d45f7862d1452000c5d8865117ee241c22e83b104320d0437f817d01320df4155814702760b1401e403580062fdc25d851b052a28a4492845d07620d0427f817d01320fc4114804a805f005c001800b01e600b45f7862d1452000c5d8865117ee241c22e83b10432062c1a0827d0dfd00b600b807b17f5005e5f8802f00062974329800b17ee00b400b85710391005e5fb800b0ca600bc01684bb052a000c52e8bb10762005c33d81a3068a0b44028805c802f000c0058bf70762194c16c8907162e00bc01684bb052a1f9c52e8bb1006a1c84282825b039211bc00b83e500c2177416982d10416050427f80a70bae049c09e84ab0a7a01344c4802505ae017a00fc2d3003d00b60018a5d17622fdc1d88bfb063e01442b88345000e00b4195801797ee0ec42b882d917762f040018a5d002e0202017c6530006002c5fb83b1005e0d042b381af00520e8c1698a3309fe2c5c483820b014e2fc400189070ace2ec439584d704c61c842eb86810c560a9428281270955006e196801a803f007c10982c107cd00e6003832a802b0cb40f58014806b000c3958a5d1632002c5fb80390ae212344c4898b02f20d7c211803480731cac0018bf7000e1c1c1958453038212dc09f82ad00c22fea01ac7f105ca06cc100402d85a20e7a007cb17001d005638f826b0069003e51980c709a60b0a005c00b17f2000c5be897100bd002e5fc8bf1002a2fbc007802d17e2003c5fc8971002a2fbc0d0800a805b2fdc50986a50ace0b62005cbf916fa000c5fb8567058a07b43f3873f0a1e0d341a584fb0a16002c044400f8006297400a8bef16322fe430a8721174a1f9c2c28009108e03ec184400980062fe43958907036229740f18bbb17821f9c5d287211632002450b802d04c609742e18191027a14ec2e8830480132fe400181ed036229740f18bbb17821f9c5d287210ace25c45be8b190c2a08142e8800f00721d7c57180af001213b201ccbf912e207ec0018bf7120e06c439085670916135c28783611466253402280f6805b159c5fb822f09ae143c0e6802c802b2fe400a8670806b01d401a80c2803714d424181eb00ea1c7c01a81d4802b00542d98002802b159c0018ba317f22df44b880150c9a192c0e2861517e2022c26b8255010e00e4045800317462c6430a89070bb228c423d80f10506085c491827500ee0c1c4c9875f003500565fc8bf10e56071430a800317ee07bc4b88b7d1746021c00a82c50116135c18c8255007208140de82b28073000c5d18a5d16321c5c01c80030e2e07bc58c89050e82048201cca9101f6040407f82fd011e1ed200acba3002a297458c81e5065e1bbc48385d91462248c38e894d01e2273401c853d0b0a02c418989d5177604ac3a6408f8ebe10f2045c2631166135a032c75700ca05e2001c0030ca502262b38bfb09761874201811f04a5021e5fc89d3010d01ce5e380730ccd021e087829a80d73e24035407f83fa0afc0504035a03600d203ad023041101ae17c8248806f190c01b40698aca01a2026c8ad028900a62b38090803301345fb4015946a05aa008c2bb17ed001e0088014800701d4003801917ee0244001400992c614ea001c0030032001c1a0807517ee0d841e5802f17e605d4169841517e202fc0148bf10032001c001834100ea2fdc1b083b10cf600bc5f987e7174e05d4169841514a62dec58f851505fe0514004875909ae1354272825d08be092c2fa852b018e2eec09e890109da1b142f2895f12c61d7c0d280b50a7610f40b7402997f6146c14a83f1077a01ac17f84d680072fc403a80191306001c5f987e7174e11a403d8bfb068203645fb83b1019a0fc414a8099144a249425d80290312000c58f81dd04b601fc0e785dd003d01fe0a2852b09aa04f203ac567003101be512852b06ea04f4480857304b500be0e681cf0bba06ba011c221178e199c32c875d00dd002e5fc89710c2a2fdc16283d10b962df439587e7005e0d4c0a28279040a10144e8842d0dd201ec23b802317762f040ac843d03ee12e408d800b14f229cc422853b0436052a037c5bb0b9205ea034c40105dd014e5f986151432066a003c0190ace001a011c02f040e1cfa00dc43d0159003e4e88a1f142e0522005c0ab0925001e5fb801917f201fc011850d17e22fcc4b8850f039a073c2ee8597034201a4003806720460e043f380d91f12) (ReplayFast.packedGroup 6 0x2c16982e9124a248c49483a117ee28cc01f803d0c2a006c2e887ad0f621c6c3e882c30326128c0da811f17f621ac5c6861880371f84291828f0039002e0058bf1000a00240098001163e22b43ad86c502660d2c1a6861d06822fe41a78bf70772006c5c68bfb031a0e845198ba70a4d006e5fc861504060a6c14b801b0fc20b84474886d0d41006e5fd860a80172fdc5f880050012004c00a8001163e22b43ad86c506822fe410187e1069e00fc1678037007a12bc30a852305320a3c00589010bae007200acbf1000a004c1a5834d0c3a0d045fc800100121d6c58f823b01de009c5f789231252176433c85bd029e037c30a8b7d06da21b44084013800200243ad8005163e2fc411d80130db20cec5f783650b4e05640ae801b0029004e0098bf680370564188875b163e2f3c16f811115de13045fb81250a5e0162009c001163e0c44004875b000a004c00d8bf9115a1b141dc84ad0cf6008a013c75b163e07141b2823517de098c2ec86791462160420f858b01d2032c48080c510ea21ac32e80df16fa206a011cba70636149a00dcbf700120c44002810d05fd00560d68bf6802700240ee400b963e1ec45fc86c50a9a080c0cc813d025e04a4027810301822ebc2e34009800a002c263850d09fa073c0e6802917e208ec3af84b50eae1d7400683110fce2c7c0048ba704962fdc02085dd00f601bc01181368017000458f800517e208ec0068311002a153c01487e70026135418d800b0d8a139409e88fb0062031c1b08bf6802700145f8804d04c6004c11d800d002a006c5e3824300222fea00dc52d17ed00560028bf1084e07340af8237005208ec00084b5001a0c443f38b1f00122e9c36286ab09ca04f424d88fb0bb62fdc018809b02b5002e0028bf10476003418887e70002002c3ae84c70a1a2c7c5f78079116e00bc12580408017002c0008bef116e001458f83110636153c013400d8a1e02ea005c00100522fbc2ec88b70fce001458f8bf1047610040af84270a0e140c1888a311296253c4848113005a2b84566801b008203b4005801502f200cc082800d05722fec08f87010bce06542438459012500b65f785d9163e252c4a78113116e1f9c3998531093604bc27b80cb01a200b4273862108222eec5bb8b4d0e5204c457b4029800a2fc40e285c507ea081c18880010eb22fbc04584c7022a2c7c18d854f004f2fbc2ec8a310936188c06883ba800b00145f8802597ee00fc1dc867104a2010c5fc8bfb037e0bfa00dc10b017205e2002cbf702d22fc401f83b91e4a3a643f3838500022c7c79c823b1c3e19c45d38bf91eea010c0148bfb1fe2004425d81bf00320a5417582b70ca60cac1508e6d04b61bcc27a827108e215342ec8d9b003e145c3a886fb013e001458f854d0bb2161c3388f7517e200fc1dc823b04c6013425a861d02820094013827b01921ce47d680eb20023e2406b801a800b00d413c875f098e04f43058049000a009401d4035974e00043f3825b0ce22fe45f8823b007e0ee45fd84bb052a194c15084f5163e06fc15b80fd027a017429288fb04d900a63388bf9174e0ee43f38001163e2fc428a8a5316f60a042598007002e00d45dd8bc1131a2624125817905860b4433d85870bae00a406e894b137a18c401c8652808719c45fc8ba717ee0b3c2d680b317f6294c028401b85b6006a01ec08d07721c941d0834f14661b6a017cb1f17de01e4017403794662894111402f97de138401785d9140e0992016cbef0bb222dc3f3884909b6032c31084e708222e84016403596c608444c6851e8063260c1ba402f87d62fba016cb970ae900a658f86c5192601c200ac75f0d3205e2009c22f076d003e04f854100d617340b2801480172fbc005804714561f943a9400b963e2fbc45b844b0bb201b4076859e801312d40e8822a800f2e9c0284003801615ac004800f00062fcc0798bf700160b3c0098a5d00522e8c003817101661f9c5b18bf70016129c00183ef042a1272014cbf3001e2fec5bd80090016000c5fb80f3059e0ec4337898d073d005e3f9898b16c5003e0048bf717e6003c00180170b6600a45f7400f97e600b4001800f00122e8c01a86010006241c5fb82950016129c1528505007a29d428a8162805b002c004841517ed005e5f88bf7001200b4014800b17ee002420a800f07ee0a5428d802f00162fdc0048415038a005a017c3bd00062c844838ba3124a260c1ba8717154a2974548402d805a002c0078bf7058e0a72016cbef0012000c185832e801f003c5fd807b17e5005e0018bf30eaa2fbc00181390e0d003e004800b00aa2fda004c00917e62fe45be800317460904017400997ee00245f88157001500265f8800917ee01a4005400997e22fe44b8800b02be00b42b28bf3001e0024001872116321d6c01881ff115a029400b819c8013000c3908bb1120e2fcc5fc861516fa29743f380090a0a0404057400f80062ec45fb800b059e2fe4016890717e618545c6851503161004007806704ce0582016c03717f600b4005856b17ee0b1c14e8bf0806f2fc4005802d006e15bc5f78bf315922b940018bf700160b1c2578bf9171a010c14e83dc8087000c5fc81d3171a18540f7897104be04d42f680430b76080c027403797f2000c5fb800b005a01a413b402d80062fbc005832f15ca2fbc5fc8bf30006)) (q (ReplayFast.packedGroup 4 0x2fe40028567000229742b58571091a26244c5861b037e2fc2003c0050ae215ac2b3800117f6097c5bd8a5d1746005c0db875d06bd000600285670ce22fe40008bf1000a159c1498bfb0ae20022000cbf70772001c5f78bf917e200fc11d82a11e72000470f8d9b003e07f47ba80050ace05a479290010ad615c40048bfb1fe20af413880110032395c1cd83731f5a002c7368385004a1f9c5d384ef016e3a6412d86f501ca1bec379800e801701f4042400989661f9a003cbf917e200142b38571000e0a4c5fd84b300121fcc0bc8c9d0fe2002c14b8708801700145298bf7077215ac2b8829112462bd2004c0050ace2fc45fc800705262fec2b884b30fe61fc4529856b06bd001e5fc8bf7007e08ec1dc80050ad6159c2b88b1f000e2fec15e84bb052a1cbc0df8395031a0504041806504e6032403182850041001e52984b30fe21fcc032835e800b00145fb800700120a24003400997de077408e40078012001c5f8823b001a2fdc00283b901c613c45f7855300e50026003800517e22fe43b8807b05262fea003c0070ce22fe2003cbf1000a2fdc1dc803f001226341498bfb14a6001a004c7e717ee00245fd867100562fe2004c28109e100160048015067600040048015115a2fc4002801306960d3430e834117f20d3c3ad8b1f0476) (ReplayFast.packedGroup 0 0x2fcc00180050ace000452e8571000e2df40eb4007800e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080000809000008090002000000000000080084000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080000809000008090002000000000000080084000000810000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080000809000008090002000000000000080084000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 86, 91, 103, 157, 172, 175, 183, 204, 207, 215, 235, 243] 0x8080000809000008090002000000000000080084000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
