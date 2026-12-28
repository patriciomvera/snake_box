import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16bed029c)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10ea1b)) (.fork (leaf 0x1da2f45688d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x184f022aa)) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d6394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c434831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021f43a83d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f821) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1762744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x4e01c)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2bb)) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619431823) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14624c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150870)) (leaf 0x1722dc54839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1822844f89d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0xd219422825) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4568a9) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1578fe)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc39833) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722a453889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043f861) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc217c2d857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224447889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19231c62889)) (.fork (leaf 0xde1a433847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x72064)) (.fork (leaf 0x1762d459893) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a632c61883)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c698c3)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45588d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61b435863) (leaf 0xce595242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f8ee)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0x20230440841))) (.fork (.fork (leaf 0x101133) (leaf 0x1141dd)) (.fork (leaf 0x19a2b44688b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x123896))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1dc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1568fc)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a625449883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61d439863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec59893) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba1542681d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846f8dd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1bc35867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844e821) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x5a034)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x117195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21a432849) (leaf 0x121812))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x173ee02a0)) (leaf 0x1822e45a839)) (.fork (leaf 0xfa1742d855) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6789f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b43584d) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c22844f899) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1131c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x12b826))) (.fork (.fork (leaf 0xb215422815) (leaf 0x5)) (.fork (leaf 0x1822c456831) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x2b3)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xce19431823) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da39471865)) (.fork (leaf 0x16a25449815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x2022043c841) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba1540e815)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(start h 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1816fb2a8)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1a433827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1b432863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10213d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2b45588d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac3184b) (leaf 0x122894))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15623c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16ced229c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a2744688b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1a432845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de39c53867)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x185703604)) (leaf 0x17a2d45683d)) (.fork (leaf 0xbe15c2781f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e6394718c3)) (.fork (leaf 0x13625449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6989b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc59833) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21742a81d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0x10914b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227448821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5602c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2bf)) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619431823) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a433849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(start h 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x172ede2a0)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742d81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3446788f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca1a432825) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f47c881)) (.fork (leaf 0x1622b454831) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18c7112ae)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c32863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e234467851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043e879) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x154878)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d639c728e3)) (.fork (leaf 0x14224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a29451825) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d232463889)) (.fork (leaf 0xee1a433827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c64859)) (.fork (leaf 0xf61cc3583b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc39857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10d1f7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746a89d)) (.fork (leaf 0x13623445883) (leaf 0x131832))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16fed829e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744888d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de344678c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c4e899) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa33462845)) (.fork (leaf 0xea1a432825) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d639c718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f87d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x19222424809)) (.fork (leaf 0x1ea2e45a895) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x153876)) (leaf 0x1762cc5583b)) (.fork (leaf 0xfa1742a81d) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023846e8d1)) (.fork (leaf 0x12223c46889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11d80a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1101e9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x6604c)) (.fork (leaf 0x16e2d459833) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19631461883)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2dc53837) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2681d) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c4f85f)) (.fork (leaf 0x10f18d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c48821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e434859) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7)) (.fork (leaf 0x1622b448831) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b7)) (leaf 0x118a2f)) (.fork (leaf 0xe61ac32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15587a)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12689c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xee19c31827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43d875) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239c53867)) (.fork (leaf 0x16e27c4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4781f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16c6d129c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2444688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca31461845)) (.fork (leaf 0xea1b434865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1aa34c62895)) (.fork (leaf 0xee1cc33857) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1857032aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d639471863)) (.fork (leaf 0x12e25449883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f42e83d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x1f22e45a839)) (.fork (leaf 0xc21742a84d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x4f01e)) (.fork (leaf 0x1101b1) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2bd)) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619431843) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a815) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21e434867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x18624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2e45b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1508f0)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742d855) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ca1a432845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c4568a9) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619c32863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16a2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234467891)) (.fork (leaf 0xf61cc31853) (leaf 0x12789e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043f841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e6f52a6)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1de3ac718ab)) (.fork (leaf 0x17627c4d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c619c31823) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x105175) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61b435863) (leaf 0xced96242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11e23445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16f6d729e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2d853) (leaf 0xba15426845))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1a432845) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ce31c53867)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1887092ac)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1101a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11f80e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744a88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d459895) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17aeee2a4)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023846f8d1)) (.fork (leaf 0x11018f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0xde1ac3384f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x10e1e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x5b036)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31823) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635469853)) (.fork (leaf 0xf21d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432849) (leaf 0x121892))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x151872)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4c821) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1181c5)) (.fork (leaf 0xda19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a839) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x85)) (.fork (leaf 0x1e22c456891) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2b5)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1c619c32863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ca38c52865)) (.fork (leaf 0x16a2744c895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233448851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21a433829) (leaf 0x120810))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a2540e815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x181efc2a8)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2d857) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce394718a3)) (.fork (leaf 0x16228448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde19c2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xee1bc33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b45288d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd214424809) (leaf 0x114a27)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba3546689d)) (.fork (leaf 0x15626c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14f86e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xf616c2984b) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19a2744688b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1722644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc2b837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x15687c)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e6394718a3)) (.fork (leaf 0x16625449883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844e821) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x5702e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x63e)) (leaf 0x2023045c8a1)) (.fork (leaf 0xe61ac33863) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x128820))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2844f897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(finish h)⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1736df2a0)) (leaf 0x1822e45a899)) (.fork (leaf 0xba16c2a84d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x124818))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1c5)) (.fork (leaf 0xea1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x106a0b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c460881)) (.fork (leaf 0x1822c456891) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61ec39853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2022043c871) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1548f8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e639c728e3)) (.fork (leaf 0x16224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0xd219c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1101f7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61b43582b) (leaf 0x122814))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746689d)) (.fork (leaf 0x13623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1706d929e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e891) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca1d434865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0xee19c2b837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc778bf)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15787e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842c821) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234467891)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622a453889) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043f879) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xba1340e80d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1538f6)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023846e8a1)) (.fork (leaf 0x14224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1101c7)) (.fork (leaf 0xee1bc34867) (leaf 0x11d88a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x6a054)) (.fork (leaf 0x1762d4598a3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a631461883)) (.fork (leaf 0xe619c31843) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c718a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19226444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf616c1d81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742d81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1da1b43284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f821) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ce324638c3)) (.fork (leaf 0xea19422825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e434839) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x87)) (.fork (leaf 0x1e22c456831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b9)) (leaf 0x2023045f8bd)) (.fork (leaf 0xd619431843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21a433849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2e45b897) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1558fa)) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d84f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce19c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17a2744d895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021f43d83d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19a31461845)) (.fork (leaf 0x1ca19431845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c718a7)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c69853)) (.fork (leaf 0xfe1dc39857) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45288d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13a2444688b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9b6145826c856f2e9441d8769056d0aee461887b11f90ae65d089ef0d4a1b5215bcba50c222b6c3c242b5860e0c040a94097812e19945d7407197621294256807109a60562159cba7033a14b40d9427d862209f2158c1610f6e1cbc39542af833a1302156c7b705572cfc59242a982c21cbc3b2872a854f09b46018266854b0f941f08158854707745d342a196722bac5c3429f966a2d4c595429d902e1e64434429b907a210c5de4299926a317c49c4297967e2d0c1ce4295928a0a4e49f815a8523183c4a28900850f11542af42858db22e82140c6dd174109f6185815284f70e441c7815284f310745d04277975e264c098899684bf0e041be815284b72e842148093022d09461a9835902b1092682b906683930724749424783923a42120c1c91d1d08fe0e48e8c847b07247454185830a36ca11dc1851b6108e60c28dae846f06146d64235830a36aa0cfc19f1b4908c60cf8da2845b067c6d04229833e367a110c19f1b3906860d08d88843306846c3421783423612104c1a11b05081e0d08d8083ff002c6bc41fd835634820f7c1ab1a3d07960d58d1c83b706ac68d41d5815633fa0d2c1a519dd07460d28cec834f069c67041ad834e337a0c6ccd1035a063466141cf835a32fa0c1cb9903050736358883080872e84021811683970e2c0a941c99d0e000474441c79b161cfc6c641b383b22e9a0d8cba50f1630b43c441a999ee33e40d1c663175102d633e80b5175506866be81611afd067e6cc8d9b031f067c5d3418b9b6a36dc0c3c1bf174d06166d381711b5104a66b48d671a762fc469e40b19aa204a2005c00b1ac635440bd800b032a06ac6b180b11a223484699800b035602ac6b180b11aca35246a58d3b1a7a34bc68f81b11a1d05ee6928bed1a4d02c66a88d0717c23422005c1b3016206ac69181951a2a06a468281a519ea061c0c2818b031e06840bd800b20ca418c642400b8016324a0bdc17b194106860d08caa831f063c65c418b831633220c2c18519b1061e0d18ce6816306ac0ca80ab034a069c69b8d391a4e34846888d131a1234046778ce1038e06340c38cc1198632f465880b1195d071e6688ccd0ddd06ce0d58195015635346a78d3b1a7a06bc6998d211a2606c667f8cf717b633e20d7cd3d1a7634945f48d26835b06b4656815d195d06b60c38cb08357345c0b78d18832b02ac0d48d02815706ac0d68195031a061c6698cd5199a33046618cbd196202ac65741ad834e338a0d5c1a519e106a60d481a7034633920d4c1a519e5069e66d800319b90696674815f19d5068e0c2819519ad06160c58185198d062e0c7818b196d063e0d0818f195106860d081a320c6418464141a3801632420d0c17b193d06560c2818d198906160c581851969062e0c7818b194d063e0c7819520c2417c64041958016323a0c7c17b193906360c28187196506160c581851949062e0c5818d20be417463f418d801632320c5c17b1935061e0c28ca3030e062c82d905918f5062e0058c88830f05ec64b4185830a061c82e905b18f9061e0058c8a830b32640bdcb9d1929002e5cc8c8680130024615800a82f30024614800a82ef0024613800a82eb0024612800a82e7002460f800a800f0024604800a800b00145e6800682e300145e5800682df00145e48006800700145e38006800300045e2800282c300045e1800282bf00045e0800282bb00045df800282b72e7c5cd8bb882b32e745cc8bb682ab2e6c5cf8bb482a72e645ce8bb282a3002c5cb800882972e240054149970a002a0a3cb7d001505165bd800a82872de40054141960a002a09fcaff001504f657e800a827728c40054139945e002a09bca2b001504d645f8006826722ec00341319172001a097c8b7000d04b645a8006825721c4001412790de000a092c86b0005048e432800a82431d7c003410d8eba001a085c75b000d04263ac8006820f1d5c00341058eaa001a081c753000d04063a8800681ff1d3c00340fd8e9a001a07dc68f000d03e6345800681db1a2400340eb8d0e001a073c685000d0396341800681c31a0400340cd8cfe001a064c6490005031e3218002818b18fc00340c38c76001a060c639000d02fe31b8006817b18d400340bb8c66001a05cc631000d02de3178006816718b400340b18bea000a055c5f30005029600385ef0009028e00385ed0009028600385e90009027e00185e50001027600185e30001026e00185e10001026600185df0001024600185dd0001023e00185db0001022e00485d90015022600485d70015021e00485d50015021600485cf0015020e17e800481030be4002407f85ee001203ec2f3000901ee15c800080f30ac400040778366001203ac1b1000901ce0d7800480e306b4002406f834e0012036c1a3000901ae0bb800080d303240024067818e0012032c0c50009018e060800480bb02f4002405581760012026c0b90009012e05b80048093022c0004047810a0002022c077000900d60398004806701c4002403180da0012017c06b000900b60348004805700d4000402980620002013c02f000100960168000804700ac00040218052000200fc027000100760028025000d006e0028023000d00660028021000d005e002801f000d0056002801b000d004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x36fa0d2c219079607946b081a503de352a1e5cd7703ca356c6a88d751ad22fcc6b341e5834a351c6a281af034f063469541a5831a0754698418d83ca0f2c1e681a5034e0f240c643cd835233f21e5c0b51a190f26665862719990f1e73c80071cf50f1675980051d690f0e76088e31d850f067c28a271f0d0efe7fe8add1ffd05160a29027062640920a2c14517610ef68238179209107f6827800920a107be0ea8d3503fa02d40ca8d1083ab07bc1de81a903a90ef605a8d0e835333dc5d48cf90352025c5d043b99d4e0bac752421384262eaa1dbc03d02aa23544e843b59762114c03841dd97522cf439e87d083b300f459140b59a0e02d4684406d974e076403681dc875f18444f7833a874f056c0b7815887332cf43d58b2a872f0b8c18b82bc872b2214482438f900e201414a434b92920d2a1c2cba90e7a2ea459e88450fad0e0e5638c6915810da632d87da86af1f5c5d443558e7a1f5a1a5c94f02b50d2634a86050bf90cf65d88a6718ba29a2199c7cf17510cc6054815883970e1c0e5421d843a2eaa195cb6316450ca617484c0864f1e1c5d24313969e2ea217ec70501c21c3c0ad42fb808204620cdc19b0425052646b88dd02a904e626984d502b1048e09c812302922ef216dc0d701b6054a070c70501c21c02137c26504de301c41842d993262eba160c56908ba157a15cca6317610a3e17084d303c7132c5fb84c48257283450b8bbc820325f435b89d0818f1e643cf8bbc807b25f4160403b91960552011c97b004500e609580239196274a010c02300722e845d2815d003e00f401a803b00420b6c5d28adb17422e9c17d88c7051e0a2c4f782ed11fe031c4898ac8818f231c5d28adb11fe0ca40638101025605de34c89dc8043008401c8333174105168129027067a2d045d7412597ea077a080c1550eca2b0207ecaf5066100966f48dfa80432e9456d80350046008400f8039174200f40ae80250076078c1a5836917562e9c5d2810101fa031c61d8393062620ec41f884b10921afc3618265051a0a2c13f87c5143227bc5d38bab07320d741d38705175e0d5c1b9839708220e3c0bb84130832063c5dd852703bd040601e803b004200e45d089ef067600d4011801f02ba0d2c1b48bab174e2e9415c82ed05fa216c41f884b1092099414687c5020219d41c283990d321b6c371838f031e1d040ef81550a7614f409282d88203008400f8023007200f401a803b06960da45d58ba5174227bc17e82ed109609943e28849107e0ae442d88c711fe0cac4a0832702020512189cbab174e27bc189834913de2e9413f8395073205e434c88c5170e2c3417b431387060c4c09588c314321a644ee42f79432277207ecbab174e2e941aa80fd06920bdc147839286ab20ec42582670516216c1aa43a797562e9415d81550e5a1d043ff810b0eca1e221cccb5716c20bc446388fe870b2e8437386f10db50d2e01c803b174a00f41a543558d861afc1aa8c330e150d2e5d082db06950db65d48661175d0d2e5d089ef1742231434c88ff0dae1c3414a412b824e04ac47e432796ae0c9a0f1cba515b60db401a8023003e00e401e8ba7007605740f1834b051e0e4a1a5cba1174a0d2c4208ba886972e844f78ba717562e9417680fd0692068c17b80c7072609fc1ca838506760d7460e8b5716c2231c1a588ff02aa0bc415d887d10fe05e45c38baf176215bc1fa839c870b1ffc3d58ba883c7007c0118035174e0e1414781e317ee0a8a1c2c039174200f401d8ba5070a21045d44385974227bc1768a2706ba27bc21e83850d320dba1c7cbab0ffe203c1c788c715ee0e321cbc8c517220e321cac7110f2221a21c9cba703c62fdc151438f918e2e441c6c2f111fd0e1614a88c711fd0d261a48ba487072eac5d280fd06921ffa1c0c76306fb1cc4395436f819a039c3834175a02205d4809435d93de0d721b6c0350046007c5d3819d0506078a177c28305dd0dae7a583e71e990da65d3819d0506078a1b2cf1d1e650d8e7c981731f290d66818835886bf20045d54329918e2e9456d832912322b221aec8c505e90d6e1b98bae86730ce481d4359867240e2098c131175d0d365ae8b53177908165d5820506b22ea216bc2d706990d66402880086af248c48c88fe86ab1afc3618706869f2d7442b8b90869b223c5d84105974a1e1c082878486972e943b2872d0f090d2608581070f0503f607e8ba4868f1a4c32643458eca0be21a1c6a513ad0d065d381e317ee0a8a098c3a1181e0e8a076c0ed02610cfe7ed84d71fb90cf6812856f204d0cee47e8c6111f50ce681a8177206d0cde465897b10ea21ca080c1010ff90ae615c8ba081fb03f407f8782866b27bc17a43338b7227bc46282f486632b6c4638ac8865f23944748934865b233c4ea42f992f20be2195c94315c223fa194c701187e1c0a0a2cbab05ee1fdc0a2832796c22ef2189c7c30f820552176c2ed17410bf65d0883b0d2e1b5217dcba705462fdc0f142ef83f2098a15cc9ef05de20ec15c42f992ee05520f1c1e3174d0bde5d5880118ae1fe217ac69905e728644ea42f19282250c5de42ef9742099c42582ed8daa30fc36942db90822ea2098c13102b50b664998c6112610b565d0883b05710b4e5d2878311fe042c14a42cd898e305426442c992e628444ed42c192f6055215fc1770b41)) (q (ReplayFast.packedGroup 6 0x5843e38380864b210c0bc89f915d62d2c5c3423b97022aaa103c44d064906360c6823a835306346ab81a9077e35ba0bac18d040e0ef46ac414582ea0512282c1750a0913fe27f85048ac73f5c7f6455d9fae3faa2accfaf1f89155e7d78fc28aa73dc412045519e8e3d7a2a7cf491eb9152e7a38f5c8a833bd478545379dee3c2a298cef71e1914be11b8ee08393395c0e445299cb20722292ce2f1c85147e7168e428a3b38bc72245199c06385a005c00b1be508ee6ab8206831b08ec0c68d2c847734a46a141fda07e07f2118d03d03f9086681f9042835b40f482140d581aa377a005c0d5001637820d2c1ad1b95035628c8219047608c406a81a51b2914660d68dce8a1706b46e641fda08207f219cd0330671051681181448a0b40840a2440ba03e102a280d01d081505d67fd817489ff3fe40ba43c99fee0f221e0cff50791091e7f9824684833e0c120423f9f0208fa1b1cf7f06c60f047c6436386c63e6a27ecf4f09f73ce427acf2509e73c4c278cefd07ef3b9c1e2c3b91da508de7518236845b3a8411642299d3e08a21e1ce9b04110ee611e83c3078a3a641dc8ea8878b0f1475b43c387863b120e4ce690391076e73381da83a339940e843c79cc2073a11ec4eb047a0f1c72f83f71cdd0f1e1e38e7c89d73924274ce3509c3387c26fce0909b737e426ccde7046b3754110c18b1b89081e6b681a883170efc0c582350442363c6b582068317062c6dc43bf9aaa0ef66948d3e816b32f405a4249997602d20fec24903fa0ef482641fd83fa4152124c249077e0ef482543bf83fa414a0bac175201e0efc802417582ea40621e4c3c9201a0efc80143c982ea405a123c24720160efc800424782ea4052120c24107823e42120c3631f3d08fe11f83c11f1d08fe1b18f9c847308e41e08f8a84730d8c7cc4237846e08e41dc8eb084730f1475f423787863b32116c22d046e0ee47574237878a3af2116c3c31d9508a6114822d07723ab2116c3c51d7508a61e18ec88413082411483b91d5508a61e28eb884130f0c76341c9839208241fb8e7684130f1c74241db848e076c1fb8e7483b70f1c74141d1848207441fb8e7283a30f1c74041cf847e073c1fb8e70839f0f1c73f41ad835a08e406a8d93045906b60c58dbc835306a411b8229041236420d4c18b1b7502d60ed80b5035207440d681cf07910d26144814902aa18941a4417d82c206e40cb817c895b000446a88a710e5100e20d840287db2cf45d88b43167e0fb425643ef8b060fba1cbc001072d0f2e59e83ca898f05741a4437d82c20df225fc15f015e023225ec15f01260de404644bb82c206dc0cc817c866f000419b434f96c62d9c5b482af17550026004834e840b07e410244b9809a019c1ea44b793a631144ed426984ca2fec13444b397521f6461c87d6819705bc06544b18ffe2eaa257c7fb175512ae3ea8ba889531f4c5d444a78fb22ea2252c7fd1755128e3c68ba4873b0e745d744a1800221ca24fca651761124e0bc85c48237046c5d044918daa2e82246c6d717410af600082bc8917265c5d7448782e628ca241c16102f90e6e1cd8bae873f0e7c5d743a187422eba1d2c3a5175d11460b9845087470e8c5d7447b82e21d8223cc15f0119045608a8ba0823f047c5d04117822e2e8208cc1191741047608e8ba0806f057401b41df83be2e9a17fc00505fd11d62568bb088e7129c5d841b582e206d2236c1610e55085610a8baa8437086c5d5445b94d22ec2227c7891749112e3c18ba488931e2c5d244478f0a2e92220ca6b176110fe0bc8b86886f1f445d4440794c22ec210bc15f0c99079600485ca834f185c5d240d5842e03546b88d731ad2359c09481a701aa35c46b38d690e29069e5d081571aa2355c6a081a702f7349435a8d2681ab101c0f28d5102f607946a88437080e03540d38d431a52076c05a81a903a206b41e481cf19762f4465e443783ca35442038ba11a7a350406a81a682f734ec6a0817b034d035669280d51a4d10ce18b831d02a510ae2c7819d035d109e5d381b9032e06ca211c9d118c6275a209c46102a50f261e48cce83cb07946ad4145828a40aa205c1452051101e0f28d5c835306a467d40b5816a342a202cba9100e1f52201cbaf0842222c4cd44019c62202c71943ff9752201439b87d887fb00140ac43f79cda07fc73543f59c7e39047188e331c4a301470e43f39df2251c77d43ef85d2132a13cc19d0991010e13c8ba101be010a1f6c2d1175d0fae5d5858f0152084a1f4cbab0436084c264805502710f7656a838287a72ebc1b9841707490e5614a839502b507860f08ba6879f2ce459a8bbc879b195c32c8653175e2e8420d811687972ec459f8b43175e0b4425243298b1e084a144c7650ed605520ffc2891756216a0f7c2030402054a0eac76d0ede05520d7c53b065106ae0ae85fc8343231c5698904833f2ea459e87330fa106565d58745100a1fea0c2c96912ca0552058c3e307be2eea055c9d518d62742005c3cb079a06140cf81a51b2e06840f781d5001602ac0ca81ab1af2359c6bd8d25035e02c46938d251ad2359c67b8cf901ea1aec5d040b199fe344c0588d271ad2342437040b19a42343c68f8d351a9202c46af41d583aa34bc0ff81291a8907be0ff812903de35246b0800b1af50f360c58dc08797370c6e842198316) (ReplayFast.packedGroup 6 0x1b0e410881d02b51b0645386148d7f25b44b781548d7b14b40cc81b28d772ebc1b982a502610d9e77c83671df5025e04b8ba886130c241878152875b1efc5d543ab87560eb410946b99ad21c546b346b782aa220453645ff8bfe0552354c1bd050609aa353c841088d1a8605a81c71ba6088230fc9e513a5180630f860103551a765d382830d3706740f046959bc61e645d24693918623240aa46918f5a2ea2347cadb0bc51a36403866f095d1a2e35a8699023d1a265698ac88d0b20d45d445ff97622cec2f0c8810571002e0e38dc30d0a002a0e3cba5038e2ea2124c5e1174d02d605a81a7049117f62fe8baf0bfd13ce7bb8f7509e61a1e5028ba08d0b069406a46838d5619d410b452b8a561432340c2750be610da028c051004200da29ecaa7154a056a0f9c53d0a5a2b0a02cc1f300b20e4a33fc425085a2eea33ec1bd037e2b0233dc431082119e64f8841b096d19de31785c102b119ce5b28b2e8ce314f42968ac882af35a40ab8d66880f2ec44438905026a101a336c41b082119a643e82b88ccf1aac35781548ccb05543a382a88cc72e940aa82890e5e02fa05cc0b901861c0a32cc9f10836276205bc707016e1c0232acb671651192e5b3859107b516763258c350b390bf60ad862305f9193e386866f0e0d1106010804f006d02865d88ba90142028c39d844102420d5a0ebc52d0a19074e0eb81d3099119365d088410c220bb22cecba9100a1672325cba9100a1cec1ab44ab974e067449c893b0c4e14f40d9412f91fe04bc47e4107886e041c25542e585ca0af2324c1390599191e405818c8ac315842af46418e321c5c5de407589821324170807502b117d62fa890481cb1904072818c81f3143c5dd40bd850602f2072c0e501f21c0a322c3ab0752078a321c8770941190607380cd0e0518fe7e78fe28c7b378c0f98de48c77064c26a82cc8c73374c11e41b5832606d231bcba9100e197c0c641a98ada124a0c6cba90952311c2554129831a04a40d44635967a2ea208bc1a70c22045a2f9c5f31751046e6f187951bc900ce08d8117097200cc0ac46339fb62a9c7ee4631823600cc08b462f975e02541f281308c572e945d88ad50c5518b62ef84748c572e945d48bb1070a1cf4403859f017e056a262c4c518261322314cba50e6e1e5422446219c0e383a30ec28b04cd17de14485f6891703ec075848a8c372b6c560461997521cdc41e83568c2f0b9c260461590f6128218dc53d174d0c5618d831502a5184e0fa81f702a518365d4880502d917fe74a82d71d2d13ce7ba84f31eed17f674a888d1d2d177e26885de8bf72bd40ce853d098201e40a9802b005206ca2fcc27304e22eea2fbc72d08d9179e40185e68beb30c448145c5975620142e245f38e7a2e922f8cba504ea0d545d445ef854a0e8a0b6cba904ea0d5c39b8ba482cf35a46b3816702da05622f6c46d02a917ae17381e28bd304241ab4539851a14e40f245e790122ef22f2cf431eb102f60de8262816702f40598702817f111c05f84488bc70a2456045e1a00e14f480445df899e2eea2eec80702b5176e1468bba8bb323fc62c890083430a540ad88870341149e26785270991175e32982168bab183c47f80c5064d174e569888b11fa030448245d18c222b9447e45218a4214322e7cba113f618445d08661108212422e6c27104fe0a9a189cb5106262eba2c9c43701d60d5a06ec5931755036606c80dd02a5172e5d580a9042a0194031811c8b932bbc5668ac88b8f160c2c88b228b8b1d1425845c395de2b3c56445718ad215c22e0cbaf059e0f841d245bf90f2227425040d3887a034c20845bd8ece1d8c0aa45bb8c1206aa2d5c45908ae054a2d1c0e501f21c1a1bec76306f916860ad8295114624ea220cbb10882116c443873b02b5167e22d81330571167639d84a88b3721f42504599906a165e3b488308b2719bc403835f189a12922c5c3130ad22ca22c0c035008a04722bdc5870b2a2c8a0f3c1e703da0a922bcc1f502f915d62298467176215ce59e8b248347068c5d0421d9756086c5f1821c824b2e9c09282a28ae30c4c592456f8ed22b54565441388be104a161c2c3057915ae41881f910a62eaa2b2c2c70579120e0cb848289fb11c4237815289f723cc47b82b886270c4c2b78bb087bb1da41ee44f5807e070401b44f3885e27f45d744f1863e0c840a944eb8f562ea2274c8e113a113867ac8f5b06d63cfc7908f2a854313442bc84ca82f327b40bc88430541047e5d0811f17b2046226fcba102ce136e04a811a848f3f7c12344d99f6e3f2a11ccfa71ef608e2226cf511ec90fde7938f40878f3c9c79d43c59dfe3c520e7c1cf1dd10f0e76a8ee8877f3b5477743bd878e0f0a1dcce371c950e9e11a8e2086e3382c7104221844237ea14ecdc71bb9062e0c58dd6847b371c6eb4209841213f47b34209841213ec7a94209841213d479e4209841213cc7944209841213c478b420984120fdc7804209839e0f1477541cf853a073c104823d1d390a761dc8ed6839f0a740e784eb1cc50a7614e84e91c990a7614e84e11c710a7611a84df1c4508d611a84db1c1908d611084d91bf9088611082351bd508860c582211bb1062e0ba818b1b9102360af80d7012607dc0464007907a001c14e436786e225344ab8367074d0d1e4bc865302be1ee433b83468703))) (q (q (ReplayFast.packedGroup 6 0xba41f7806f09811f7e2da86a886f70dec4b58bae893f127c2cf812102b51c2e4b9870a8093011c02482128fbb067426647d98c4a231450c87568e8f1d1c0c78717174d0f461ed805d07a11f5e2c185911655105e20b837308211f563088ba48fa700f40b085f28fa32e844fd861109210aae4b382aa8c431a5c41b883087eb38fc1fa84010c4117665d4838f09650e5614a83950c1e17623e7cb3d17511f2e27284e702b11aa63548be701791f266f1879d1bc91d3671e8e0506e11c262738708889302fc3a684488947128c61884488e471c8c5d447c59752195c3dc8436800b00140ad470989ca1c223e0c06f09951ef60ce87168563063c15847bb837e0bba3dac8cf13ca12da3d8c7b70f7205523d7c7af08d9187e467861e8ce71eac33947af831e1d1c5d3853b09811eb63158b228f4f2e9c14181bd05651e8e72e86b71cb5035606a8dd31bb51c767888f0f06f625ac5d740c38186056a38dc71b0e3a056a2a1c3130a862caa20fc62502a91056208841f082a2eea36ecba5106a1b723d0c585055d127e5d8849f18b6116a3cdcac9189e2afa3cbc1af0a760ba461084c28ee72ea459f88410f6e1dca3cac10702b51e4e43d818509411d5e35a803d13a1165e42986970b2d1b4e34b88308c570dec4b38bae898f026426341f181ce1d5a0f4c1e903e20a92263c289098d178e59d82408a4b2b542f1451d8a4a14747188e331c5238746028e1a8bfb2ec459e82b88ab30dec1b984228aaf27944b389dc891b2384560436397522cf42c940e7891a039c2484241964a315c59642398d6e18aa11bc241046d08a6120855683a3074411440d581aa37c211bc6d30ab108263698fc0838f0d8c7a88f6a816b08e42fe80b5038e0822116c22d0bfa08dc771478d845a3b7a36ac22d1db90d8e1b186d4847f3dbc11f475981de1d6235bcba5108a2ea227ecb3b0d6d004e00984fc8e53027c27945f38866054c209872883470c4c0d1427584ea17cc224468d8d1a2eaa360c8c30d811af60dc86bc8b3b16745d44615919a18523afc7b3175113d618884f48acb115c173856484f3161413c4317862e1d7a332c09f0cc91b8e18584690dc5166e4bd859a8f17117c1ba82c7072d0e2e0fb80ef071612fa3c4c7af0e5e1d8c23646958d2a379214ec50b05391e1e0ff8853054d136e26d8ba08f0b238446f81548f072d8c596478195b604ba3bfcbb11676167a3bec46908d6054a3bdc7b316491dce39784368c5b03e431647618c16056a3afc46905c91d767b6823e8eb7017c01b44fd89fa0b9232ac961167e1eac32a475981e2054a3abc12f02b518165d286050db918b65d884930c59119608e8be70229118e231846502a505ae5d4816b086d1d565d488450e7a05ac340433386662ec2332c09b01221e9c33245d191161742124c2490aad1d4e57a856e8ea33d5436a8f6906c51d3e6f180c71bc91d36086815a8e97006c00c816717421ae23a4c8d9143227423a2c88109411d0e77c8c191df5113622682388e7f237c0ea403b91a200ea38fcba7037a1c7a39dca1913d22772189c31317510cce39e8ad5057105ae628833282cb177c0b2816b02711cd65d58e1b0802389471d46a7974a18443534157974234f40ab473191be1282396c4c100fa1322395c6b10e5503e628980f887eb39041fa8e1b1c49161e1bb8587058109ae1358be704c51cae4b98a1508451ca617183750ac91c9e5d088410335187e4b3861e83372e844f786110919038e5d5858f033502b607180ac8e4b38c43618e32876f0edc4e847238e7e2e92056c0ad08f1068e59f81a28e431b4c7df471f8a6a06ca38cc2d70c691bc65d3852d0de21af238bc52d09811c4e29684c88e1f00c40ac470d93e227941d04181975206045d28835086d1c2e5b38b2e87ab0f5c60883d48c6b2ebc1d28bd9073d068e5d781a305a218d45d841a3975e10a41d24097812e068a384c53d00060562380c00302b51bee59e8b2e876f236c1db46f98d4a27bc4e9459b9196166a37bcadb15951bd601a802d03bd19a65d881550cd11a463488ba885ab2e8430882d4866f227419b46f180620782348c7b303b9165678183f28a4316142ca8b2a83f71a440fd8baa8a1f143c29046ef86e6037c21c866c852f2cf414b86eb85a22ec2374c8c50dcb27bc4ea46e386ea0b9c16146e18106056236fcba50a2a2ec439e8ae9088d1b765d2873d15aa111a36dc8d90d2512f605784bc82af04a40ba81571aa11ab635687670db318942dd46d7975e0e6c60d839c8d27286435889d08aa727dc5018bbc89e70b5c34984a0849313cc2a942399f4613cc11c42478492091a1b1c4f306c5142e0e3850a877b17f41de42298bfa08a2116c5fd045914be2fe852e834b071c0d240d5838e03520e7c0b5038e17f40e743a7838e02d41d3418b816a071c0c54221838e02d41104175838e02d40ba4129838e02d40944235838e02d411a8e268a33002c28c44ff849213fa0a2c249028914161248504879309241e443c184920f022accfa30ab1155e7d18556847f13cc11f424189e63dcc12046d59f463eaa369cfa31f590b5e44682d7175d1b3e355897d13a11b3617383d0836f06dc0dd81528d972ebc168841706e60e72364cba101be2e8420e86308d8f067410d42d9975e055435f887b05b1070e0e181c502a51b161fa8e051c1d) (ReplayFast.packedGroup 6 0x38ea07dc0fb1339102e6b48d670816059a06ec0dd0b8a056a368c4011c391b3613582a701b607ba104c2091fa516567e9823f0e41069e0d385948d7b3bb430346a193ca233c4e9416982d20592339ce5303b5193e2c1815304f61b3230fcded03010d4e32b8352802709ec00981528c0f3c0c0d345fb967e1ee459245ef8d6a187a205c1710e350d4e3d4868285ff0d4c17f4025804a38421edc02506e10cc615283308353102c0d4433187b60f5c16e833083a3393c0e843d187b60f4437045dd8f620aaa15ec2e30579033e02d80cf09e916663b484cc8b2f1cdc25943c3967e19ca1acc3c306b115de06f86b50e9110fe421843e89172ea432f848b031914e659f877a8a33233c56545019c6208ac719449189220552266c8c70ded12ee1418baa893b1efc2cb449182ba0d22221cba50c222b6c082416b97522d3439e816a85fb193c17e442f82de056a1e2c9fb05b10eb63db87b905b10e9e2bb8560839f073c1ac43978d46181c2484381926e30cc49d437d84fe099a1bdc807100a179c4a5815a82f714040d440b58e3a05ec3ff80b486cb1ffc0bd86a086b31c741e243398e3a0d920e7c17b0ffe073a172c17b0ffe0e9a0c5c17b031508860bd87ff044104a60bd8128804b1ffc01242358ffe05ec11a42438ffe1462005c7ff0016380c70c41e983d20ce20d4c1e906b1069e38e8f18833f1ffc70041818ffe37fa08ac71d1e3503de40285dc81af1f2c0b7853c80cf1f2c261403581ee00d440083dd174900d607b803515aa2e9201ac6b301be097412686db12fa25ec5d381d512ce2ebc50c88d913aa03dc033824315822b2c57a81a705b60b9c01a8261075900d607b86b304ba093406f80d10db625ec4be81d511b22b2c57a8ac1174e0eac4b38baf14322754217837b01ae019c12182e70dc61ba41308bab10a6060431387d9123201b41c981a9033e240408a82d7006a17ba0c0ca190db625ec4be81d511b20b9c5658aef15ee2bd45d383ab13aa1c140e68181024600f459887d70982063c1be8ba4834f0eac217816103321af40aa81e10de2189c0d581a70da2045404a8ba900ea2cf422142618b1e1ef20cfc7c70122025c5d4819f167a1ccc41287d70bda116c0c78a7d0e2d06a64788ba90e6617f20c0c8c50d5a2e9206bc0d701b616ac07b8257174e06a404b8ba9167a1ecc13082e705b6060425d426181be1b6c3eb88d912f6286408081d507560e020d4c0f703521f3c22141a981be0b9436d8c6b175e0dec1cb813104c2090c07b849d035223644bd8a19020207545d383ab049a09741c082e707520b6c29c819903ce07821d5c31b0a5a2afa1c0c0f711b2035c06d85ab0756063c5d2838114321ab43fb43ab89821d4c5d242e594321acc172439781be286435989f105c903de06f86b301ee27c4197ca1905cb23644ea40f781ee233c0b08a190fee1ab45d240f781ee2ec416d82e701be035c06d85ab049a0974359861f175e02545d48ba5119e1da44058adb17562e9c0f9858f033a1a743ee81b3006204e207bc0f701be1acc30f40f781be2ec407b806704861acc5d782c705b605844678a190db60d743ec81010fee25ec08a81d5034e06aa07bc74305b60b9c00080df04ae036c13080d7176216ac07b824d04ba1acc1728a190db623644ea837b12ce25f415e839d175e07545d483130ada1ecc3eb839710a62eac5d385fb033a0eac29c81e707261a7431381f3065d0e5e3598ba90f6616645d242e580022ec42d5880d06f6259c4be82e5072e0e745d781d51752238c18985690f66200c2668ba4901b2ec430f8baf0dae2ea43d9857090072cac5418abe8e87058403380df04861acc50c86db11b2275408087f712f6075431281ab034e1b4408a40f79762037c3a186b301be03da3a1c13106f61b6a266c80b175610ac5d340f794322364055406780ce1acc06f837b0e9103d659e877a80cf037c359806712ce1d22033c06701ee03d409883a307420b5c1898ba506662ea2221c7430fad082e1bd89670745020e5698ac080cf2e9406d80d70ed2019c2d5880117622b541c14067974a1da4221880300ce095c126825d0d662ea44058bab101a0ec41058ba7005e020c266831b0a5a236455f480d9756084c0ce8ba68107020c03b81589017214c3d28598805f00bc022839288872e9412b824d0d662e9c404885310162ea20f2c44303c9202e3d9859890132eac0ce821c90072e94359858f0e862eac42985991751127624c849d07392006235846905b51d0e2c783ac850b1d0c77241e9a05a164481741e783ce07a40584281850a30bc14045e9824217a2115c80b04562eaa3ffcdf503f637da362cbab1c3a38a436247fd8b6e2cb21dec7211fa50ee61dc83bc811b02bc1bc808c87b30f645f183da844f38c41138e3282eb16e4354415782f605d40ab474d9c2238943a647fb8daa3bc235cc8cd11a605520bac1750d7101c65d88159059e01c23fcc37502a501ce03981588fdf199c3a447a38fde2c8a3cac4050f2907463d181d0816b1e8c05a43bd8f460ef20edc7a303b514a63d1852883931e8c0e441cf8f46073a3fbc0df0ead1fbe6298b2c8e771a6439d47ed8d3227bc4ee47e3812e085c3dc8ba88d871f8c361880504391f8e0ad86c3100e08723f0c5150a191dce5d486610ee503a61418262806f03a402d803680df)) (q (ReplayFast.packedGroup 6 0xabe04c8528837325ec39840a1802e00542b54019803a00642b5407b812e2cfc3d5864680f325f42eb402b94362bcc004401180222e9c01588e3037e2e9456d8ac080572e9c206840f002200ac07488e3174a186a015c01111c601e40158029037101e6008861300f201ec47180a083732e9c0ce828303660c6c5d2879a82ff2784243417d83f60c4c2a385b281432e9c03b879b174901de18d8af50b1e0aba008cba7081a103c18f83210022184c05e401180220c8418f861280232e9c1fc840911c60e5c0b08197037211e40088bb108c205f4391817f174a0b4c5d38ba90f662e84050852d00ed0b4e50c86ad1025028635d867706261d8a03bcba705061f12008c39702c20c6418688e3064211e45d7840d17521ecc59e8ba50e1e20d439e8ae506ae00444e0803d0c120b4a008c8350f662cf439e8357174e0a0c572870f0372065c471807715ca1cf441a8b3d174e06e4008816109f211dc20981e101ea127c3ce803d0c06112a03bc6fb01ea15ec3308587043a028424f822b052a188c50c829900ed155e2d1836f074d11e64b389e505ed0e5e5d38409081e238c27880af08f2025c057815f14321ac42ab8baf097a1d7c5d08ba913de1fb441b897b05060e5c0aa881510a609ba40acba90eda1882409c03d0fd902de05b815a80e707843e280728fff02fc2f44741974a0a2456d874083231e74193404b80c6012c10a405d80d2017410a416985ae0e720b2c1911751058e0b2816902c604e23e6cba517521cf43d586b7070a02fc07b47418e5e1a9a2fbcbaf0836024c1ce44058e8217da0c8c65b080901c65958399062601c2092c12503c2015c0c847c583c200c40d940ab8d62286405547c387ca0e82056c09301591f065d8873d167a167a387cba90f662ea439e883506c51a4604b86908d471cf459e845a8cc3315c3f483568c371da430d44fd95ea23643cd42d997522ebc59f8ba10b9e19843b986a30d3e0b620d8c7c10981043626b84fc8213043408481b08d071f0c3414077974e14b40ce82b304f21cb40f080770e1d1dfe15981e1006201d216fc2df02b1091e26c8246846b08d40e843d7944e28441eb475382b204e43a94777812e191c5d444af8f9a12ba3baca6d05d6135c0f14763812e1a1421b46fb8f661bea3adc6310549143e5078bbc859f259c5d782cf0a1d17f639e85fc8e6b055401e84ac859327c416446e9918a155a2f4c5930bd2056a1cac8c507291b160db875a87eb383c3628e2b07e91b9646786e48d43055433385ba8bf32e842fc811e8b8b0f94053814f019508d60ab850b1bb6187c70882350b8a2ea2343c2e708d2098232bcad5158108ee11d8aa88c7b3b3c39a442188421a1a2d9c03d164905ae5d4865702d515fe23387168ad7378c6f28ba70c7a1ffa195c973065505de4f7897302ed143e31583e10c6913ae1528634882b07ec07484eb17550e9e5d48b3d09510cf635c874502a90416082831911c627944b389d30d610ca63bb877511f904160828ba9101d0b7e09c82df099509be5d5819d0651041608287b31751041619e826f174220ec35281bd0ed22e844f4845d0a6a16d42868add0a2a233c082426f84de1ac44b386a084df1ac419e845d0a6a16cc3b48389175220d40de86e901be15ac418850f175609bc0ff83a704e215fc21c84148bff3eec31f438d918e0e3219ecba9106a2ec45a6873d0f8a0cf43b3876315aa17fa19ecba9176220d4348865f0e7a2b543bf844906791ba642986e88fa31ac440547bf90a61efc36945959e7e16541e0465d815e084a0c8c19102b1176e13f85da825f2ec45d4816b0e7a2d3432f833d0b3e1122082cba10fa218440cd865d020a0c9c061c12f018517464fd85d09023112422d480f8f660aaa2c6c58d03c920363d98b3f16491b4e41d86d2900706743894801837a16e428647ff83d605623fbcbb10fbb2b5415c47d989c613745dd47bd93f61ef2250c2eb094109460ac825100ae0d4231fcfc7067e18fa3e3c1c10f8d1f3e6e1863880df160c037475383261c4a227c0b30172113a300c60102a9161646c87528aff15fc0f24213975616140ce82128d8f2eac2c286c68c730a7431c818089ab177c29744c58326135426247c78372054a3dec61115b61ae447e47a9887210423a1c6d50e850b965d482e508020ee23d2c88b11f91e4e462891112091cd677283f306b10dee4a4837a8b43383c39a41fd8cde0d7a0f4c1e903f9076e0ed822c85ef1ac417b459d852a16843118298847f3d5411f42318f1a3bc2085c10b02b506b60d6823085fb167417e477b8e6a074238dcd690e36359a3a6c12904791d0e77887299e0e067a390c6230e0516567aa85951fcd0efe76783be8e3b229430a47059e8a3d62297c2eb03c50efe1df83f30c0d14a6465809f0f25127641d849c845b14a411641c9839208b210cc1c90a5d07a60f48218835b07a40d64115822a3cc20cfc1151e5d035606a819e83b739540ed41819bde06021d6cc530759122e2458bae8ad707ec2b546f795ea16621cbc3971741131e04784c68de3027439444f3813a027c279432391c60c8a1a9c96906a50a061408ba08d5b2324356461592da18522b2c3750ac9060e39181828dd31e9441846e18426015410d45c58b8a1d3236dcbb115a6222c15c46d193ca233c4ed4177919e28540bb45c58da2) (q (ReplayFast.packedGroup 6 0x18e41ba8e15039219cc70283f487e319cc0e4438787e20722187cadb007f233c5604037807e06ec187803681a70e1c06945bd833a1e5a12bcbab1c36100412b43758016385428e410186ea04022cec00b0a3a381470945879c362eac005851f0a3a10047038e128adf1e1456545438a462002252c5cd0bbd128e7728eed034d0cee5d48ba517621f043e640eb89462e92066c0cd01d61292123cadd0faa0cea0d4c247035114de0828bae86ab2e9c14181f9037a0d521afc6b10ba9040e081812106bd13ae5d7837709d504de1c481368a632b7428a8904817702ec49845299fb63f7455284e5008e2e9228cc5b50b0d12765d487730a5111e62da84670abd112604b818c88870bac4538260885f16e43774355974e2eac2968054843f2bb45678aca80f702bc03d821e80d32ea4420835480c701a403183a287e30fd433943dd906a2e921a1c1b701d1076650c86ce814b2d943d5866503b101f64be80a4806b00d450c4055974e09e43d0807d00a908f62988537050a3bc20a7c157047905365d7809507e210941d140a7829e029c0a641d19c8e1b140e843059bb6187a165cbaf016218d203fcbaf02b20a9417083a500fe078a00ec7c500ea078200bc01d002e0b2a17fc15706ba34f2171c6110f0107c64678ba515b607c212ec3050685095e7148e3e849b3b941f986bc83e32e844f78611088611e40f840e38b7a1efa011c9f113ae008c4be8140808f1f242174035849a0974071803517562e9c12b826f008e009c0248bb107ba2e92013c77d004e0aca01ac035174212745d242cb854a0b2c17f42c395a61462071c0e3174d084e5d88ba9167a2e9456a8651106a1122080c2e30585038e0248bb104ae093408080ef01be2e845d283dd093a084c2c280e2842701245d8810101be2e845d2849d17560f743ac85850d0d0756463859c82032ea4126825700922ec435988d913a200d45d0810112f607543d98b3d106e2e9436e86bb0c0a1cf4328860b06d217b40c786c281c72eac2c7814701c501565d5819d0f8a1b1c10980550d7d14be0ce862709060acc55f40bb817624ea241c627063606ca1fec5910a850876039821c81571da4369404984ba02ac126803517422e9424e876917562e9c2c7819d009216ac01388d9075606ca113c22707fa1c92231c8351751103e3138426805b00b41c940ab8156103c01a835d1741100e2b481368687145429540e78a2a075a055c03517420d740558baf04ba095c1a180e7174d0d0e2b2875885ef0c4c2b483f8824b079c09240e7974a0adc24e872305ed00ee3d986e513de1bb401d862081872ebc1b985c080771dbc3b6803d068612dc37385d70e7d00e64f78ba50c2220d40cd82d501ce194c01c89ef174a184441a84470b7a1cdc39783270076030a179c8c505e50fee11180ca85ef120c5d540ab8156259c5d089e911b20bda1f4cbab033a0fa2055c0df11b202aa1c2cbaf0ad219da192cbaf012a1f0a173c939053214ba162c65d17550a1e5d78313167a1bac36b427b87f627c425b414b92fa25ec2de40cf8252055c6a880cf1a7504fe498813f1271051e5d3819d0a5a1a1c05487c70efd0506333803b13a904ee231815304f60b1415e41378b060a1a07dcba705ce01da041c967111603ec3dc87b70d7204ec07d87b30f721edc59e873d12ce222c53681fb0f562eac09b87bd1742020c5d3413b8da219844f286090bea242c19e40838f661ee43db86b90f562eac0fd8175010504de44587bd17421ae436d876b030e0cf45d382eb050609ac09d81750ffa1e6c2c88a750636135c09b413b8da2279448585f4826f067426140fb919e03ea079c0df01e6173a07dc9e5167a259c2e88ba10bde052c445873d14da174c3d285f5026a04dc090815b0cbe03ea09bc88b167a1cf45368967028e025c5d08141064a04dc09d84030da10c961c2811682832cf4192888b0e7a29b409a8967028e197c0ad8aa102822ef459e873d111629b409a861902b5052e5978b2516c2052c5d586890ade2b2c2da87bb174d17be06f85ee828f05044ce87db028e04ec14d45bb83320b3206dc08f007616ea032c1050d51003e06d803f001d01360268065042910be08d842f0ad51bee0f7855e891b25ec4be803d05121232323c9730c8d177646f88e10bb91b160fc85a1975238142d0449384e6124a35fc0730326056235dcba517621cf456a865105122042356ca19118a1fb2351cbaf08361aea350c0f717511a6e0b0803c8d232cf41fc464b8b160b843254685861a2002299cae50bf9148e291853317751a0e3ad83a08cd7239c49d466193ca1e92324c4530c9119465d8873d15aa167a13acad504e91126387873d089210222fec5fd1761191e5b1878318a62c8a30dc31b126112f625e85f282db1adc5d2873702da112c3c883ce8b771d9c2dd4447974a16f42234603820a2e92004caf90011175650c86e88013289400445c5974e14b434d45a38ed22e922a3c3130ad216ca294c6bf0a710296328866b042d028e05280a30e3510f639c8aa714d90b062da82c0882f10f420b44f981aa370c0d2449f8b222dca092c125174d101601d86a0825f04bc5d2423581361012007c00f0d890886110823488f317545d24477813e1d02206c6850d2110263518bb087f32cac6388b24872f02542e2431f92fa1a0a169c96d0d81) (ReplayFast.packedGroup 6 0x11045d285130a620f44486843108761664252409f90f6160c23385b5000227ec12382030f8e075c30a84f105d6066438b409d8f8e160c1c484670b6a1bec06f8440801b03cc00085b5026e003419081ee801b2ebc2338ba70a5a18ec04e82a50b6a04dc1018ba70f8e07bc0068759088102761c48635073e0e945d0809708422e9430882ed10822ea204cc099013a027c189856906da0f12082c5b5061a14542338ba7037a075a079c8a7118603cc57a838081e72e94079810517622ea41698baf08ca250c4a0893f128a0b4c5d7856906fe026404e809f17562d943d5838f01ba216461d8851032a0f3c14a818d012e196c5d0841b073a0b5c39a410783fe214c1314105914e166a079c099013a027c39a88d5007a229c50c8af50cd612da078c3110382039a077c27d01cd036e2148286818f0de43fc40bd95ca2d244f6843e8103034430e406d8e52067c032c2851dd900ee32b8bb0806b003c0a9402b805616d401a8baf12ce20345d44035806a14d45d34035974a00ac2da825900ca00d45ff803b049e01b42d785a7010202f45d487b3164a2cd435884231436283c2318179174e065c2bc81e10e46031c3b480ea817b12f45d088cf0df102063958413015e0de43af857b024a0f52036c62b00da1ac40b0803d174a103c06d406d8be612f425f809705aa2e9201dcba900ca1ac401d8a19084500ee015815d049e2ffc01e8ba70a6a017c0d9818f0f122e92015c035007630040fb81f508ee01945d481fb03f2203c5d785f30866014412a8ba70a6a017c03681b307ba0cac1528211041e0f543158b251672168c0e6884f005500ee01d8baf006a02f45d3403b8d620204046803506f212fc04b8ba9174220dc032803b050102065d2878b0102054c0ae81c300ca2ea43d98ba70a6a0a0c02f81b3031e0aa401e8748805700ac467821f044d02063c581c300ca2ea43d98465001a11845d28835174e14d41418579032e109c39181e10c4e05e406d87d3164a108c59a8a0f1436031c3b480ea80cb2e94032808101de2e9a040c45f01e20e2c0e184610eb202045d785b9174e0a0c082842f04c503c60408baf13ca11842dc831908be1d6407887a90396057404b808117520eb45d78ba908ba0aaa078c09701022ebc2dc845f08c21d644b3845d084203c40fd8c0103ee2ea40e18b3f04ee122c07980970d6e043c17681070ec22e82079c53904cd03c60788283174d03c622f84610eb202042dc80f10a0e098a078cbaf020a2e9a040cba9060e2e841b9878b0b7210e418c884101e611843ac84110842106430880f10826070c0288699069a066c04b8715174e14d4141805f0b1a05dc04081b300da0494198815917c6083406540f380ca03bc5d340f18716025c17640ef863214d440040658b72308c2898ba500ca03c406f80ef174227bc16c878b06e617cc0e18ba901e6193404b8ba70a6a0a0c2bc858d024a125c24d839e85b301945d28baf01e62ea20e2c6b7106a0992032c5b9063201944f889e506b61ea205ec603017901965d48ba50a2616e421c847709ee13bc5d382830b1a019417784650a6d0196323806506e6049417483d880cb2ebc16c842f00c901460e2805088ef163c2de8ba688cb07e428c442f83f607e41558ba886a327ac20e84b680632e9c0de869d00621e9a033ca7900cd0b76492891b1209020616e835101020f6220bc1490f35100e0c381de82af055c0c08dd3029d0646307819081fb16e407e4125824a2e9a1bdcdc3025104961f283e102490d3620d84210c990afe1e7834d16550a8e6e1829c844b0c6c29a8ac681172ebc1b9867681130dec07b405383ce0784151819300a60a92043c61113de23fa042cbaf01120214043808b07c60b2c1638153088219dc2768225057d0fc60ce82cc878b0f145d74129825206046e9874c870f090c1c343c380160d5428e825707e1067e784819e822b3c2408a43759e0e045211ec78d04790dc63c68ef286cb1b5411e40d581aa384a1aac0d51c29002e06a800a853b0d941b8415782ae0a72094c12905390ad62978ba680ab01545d540238836008a01cc0391741051e057814681cf114c073413b856a04ea123c515048d0cb61aa8baa860f0c6421742ff92ce0f0a03ec6ab00f90a1e59f8286846b0ddc20141c98a662ec2007c307001d036e04880da81a7027c11a40ad86f202b2067c4651741005e16e80168137026c23b40ab974a02ac3b587650ed2142c0ab85c11a7902ae27c80ab1c8e072405580cf01a507262c381c90ce6095c7028e1281a7391c27c859d039238143398e1307ea0bfc3e740cf8b9e2e9c20e830d0b7205d428581f503ee04a4067815301a63542113c6b10f660a7c113802b0a1d089e5de81db93c20cb2055c5cf174a02ac3e784f91c2a0dd420b85cf174a02ac3e784f91c2a0dd470283f503b6089a20bc2570b42076a113c0ab0f9e2e9c7028e0f050606f441a8adb0b320c6c0ce85c50f8a089c71d8e251c3a1f42113c501044e1e743078326815720d43d98adb174e04a40ab8d511a7a1a5c06880ab0c221bf437f86df0dca0c344678acb098e0c6c400849d0b720c3420b449d975e119c24e45cf974a173c3b4830e8b9f13e42e78d3d02ae1f3c70a83751c8e07243398e0507e9173e5d2830f0ed61d942e0c03d0d590e1e28e83868a17391c28580d51b86))))) (q (q (q (ReplayFast.packedGroup 6 0x2ebc1bb80e315aa1cf40fc8bab0406080460181fb0b06236450c83ab0cfa2b2c09e8af700b202f417a813311b2002439e8ad5167a160c6018201040607e45d580e3175e0ddc2ad854d1432016403f82f5075607ec06684d70c760ebc2f581e309920b6c175818f0b360aa42f6803d0cce19d40f8865903bd04ce3fb87c105ae21f431a83e707ca05fc551870906c61904099417f8a9a156c0fc8bab040207ec2c185eb09920b6c0c787870bda19d4102413585b60142099c83d05360bc40bf407f91b219f41c1854d0ab62ebc1bb82030402300c077827d0dc61fdc0eb82db0d9a0b5c28b85110b9a0a34165405995aa236433e83ab03f608bc13a83150676078409a8aa5026603bc17385f500b227c403f41e1832607ac0f040e395aa080c1008c0301c6020c20480ef91b20e0c33e80ee81e3115460181fb0b0617ac0f7815d01e2055456382ed08d9038e56a873d167a102453680cd975e15341bb82d70c6a0f942c1809f167a156c56a873d03f22eac0fd88d9070619f43a98003110e0bd407180f70952025c1ce867905aa2c7401e86b501a61e1c066815a840b07e40fd818f032608140e6870109d5040e6e181a481c71adc2f8859301c502de5d581f7020602da12ccbaf0d6e1d542f480970006188c1d182a509ce064c0f1825905990c5635b87fe839719bc0e54239862a1bba0fbc80703ed05ae3d58b3f0d6e2ec411c873d15aa05ac151828885df1e14177410b82161c22195c4df0e050c86428885917790c7635784e8863305840cc831189061012151cbb10bc102761ed809d05450c363b2866708450c066a88d3d0226020217ac6af0db10bce1e383c9038e17fa08bcadb118e101c07b818d06ae025c41e8117071905a60b1868a817312d43e240b3817202cc22540a39c36069c0b483b90e96028c00283da8077115401d42ef8cce18020cfc41d033d0bb60c7831b0991067e1848410821314b413e87e0817f2e944208109017e067a14ec8050b2d08ae56a88d90ce201520b4c1291c1e2eac70d877b08020a741154113822604440b483ae82cb021c0b28294857f3cac2ca41918c520642159c63b0ced054628a83ec800f0544320800684bb158c12e42999dca15041f941918322056a12ec2131fce06b41e0817a838f3d540e341819bb60602122c4d91fc9090e7a185508017002c28f42178486147a109d01b09fd083e80d850482f7406c0bd41f1812e085a0efc683175d019e2c88066828f2f8c0a341cd83be2eaa03cc69f00f106460c88ba48337114c12e408395aa020a0a6c5a705d9014618e805080fb1ee403e4101860204020a5c52d05c104ee29d819a824b028400c807e821705343ec40f59d9e04ea071c0eb017e042a053c9e113b502164f085f48013083c0048453174a02144148212810b20d43d981cd029615d2024c57d010900265d280090ed2084a015c30d0d0a19ec29140298972136a004c009175e0d7a004c02b0012083c0de80a705060234024858f005200242c28ba480531a1c401852d09121254286857902a600a41594049841e029c232800901ea25ec4be8245005601245d288350e7a10345728447022e1ac416a40a797562e94358880a80572e8409280098d622ec400480390056083c29681f1033a163c14181bd003900e650c86e9175e0b542ac862e80571bdc5d240099762083c0f8802b14320a0c0de8ba1106e236417782bf175e00e40f88bb1041e00ac17788d9174a286414c8465001100e6130852d0b1e0674175893115622e9405382f50d26076401c8147003a27c4315897b01c60b440318214857f259c39d400980122e843d981790e4e25044a18711057d0bbe141820f037a0452176c5130ada10b424940a785c2029a0f8cba517561f42053cba10d4a1da40f84061888a018405342e18a2a1a12126cadb04990b7e1b980110cd90b6604a801c85ab27c420d82f281b7036c12042d39d9e3b941f98742856f38147074285975e162c33c8676849b27941ca413b9db2093208ac6270565003e007813a800b046c3e4800480cb3cdc2708f4306ea019408a41fd9dca08c40fe428181520f941ea4277837606dc2d5861684c7013c1c9425985d6186a12ac4590b75093e0c984c2848f11541f7422b8772069e76d8eed034d089e17084d30985076e50781da84232ebc1b983e10c96030a107cba50ed20c3a106c47f08fa17da0fec72907e50016002856a839f073c1e341f786de12a20efc80703f901fe192807e8397190438341c38c4e063c0ef419f81ee067a0e0cd510e9a38141ed419f86d2056a0cdc4c505bd01b676c806c82ef2bd420b41378b1e16f2092cba50e7a0ada036c37100d9043e6e181291c0a383a082cbab015208ac02680ca81b33cdc79f409f88aa0a3a04ec74b0ad502661bb82c0801b03cc2c181051186119c2da8001174e0034189854d0ad202645d48baf174221ec30a82eb113a110c38b8bab03321eac06c8ba517522b6c31b829102b603dc39b84b30d6e20d4134400d81e62e9c2da8137001a080c04f400d81e60414006810f08ce2e9c296863b07122ebc20d86770b6a04dc5d38001013a16d409b8001064207ba04ec2030139043e5d082d7174a2b6c1d7409f93ca16d409b809f174200043e3887b08ce14b431d85830712230c2da871d0c2a0bac38b81e3033213c40a980d90a1a) (ReplayFast.packedGroup 6 0x2b5446c86710cfa01142da82c108f20cb4135804f0fee167c20485670f5607fc145828d04fe0b5c18a82690d6a00bc2ab810a808b2b5400488d90cfa286459e873d175e0ddc000858307061e6c2e4876b0eca2bdc01e85770cf2173402785b70b5a16942a2804503b21fbc25b87ab0b7e2cbc03486d7074213cc1ef84d50cd101a65ab87ab0e7a002404b81dd0eaa0e9c091826d0f0e03dc3f38720809f2ebc46c87650ed600f433c80090aee2b5433e8a19167a1cf41bb80010b0608d413287bb082a1fdc2cf840917560b5c12c404597560a0c46c8ad50cfa08aa017c5eb0992066416d402d81920632010c08d01f606da00acbab02de201c07281cd00d206340e1818f012e160403a40138e12025c403818c801b1c4c0c781cd052a056c31182e6800307e45d5800106a600343b287850512313c0fd801503f607e45d58001001a313c1a982890eca1e140098bb108aa300c1018187040204243cd800e802b279443d8329057617d43bc85d8801f2cfc31b89e5055e21ec19b890d120e183c3bc829d02b500360fc8bab00020d4c0098bb108aa07ec2c1800d035e063c1548785001e2b6c4f282f502aa0abc43d8792801f080c100800e801b00040098bb103f22eac0fd8967167e18dc00680131762080c1008c0301de2b6a006c24d15b600fc2ea87b501a60034333400180262ec422a80150eca1dac01e8c4f175e15a41bb88d90aee19c433c863b070a00045d781f9002a0ddc0098bb108aa1d943b5803d11b219e462786710c760e142bb818703f61adc11787c5031e061c01780030eca1dac01e86ad00b2025c2c0802d023900060c381f917561e1c00187650ed600f45d7837703f61ab40ef8097063e0a24000833703de03dc010804f031a046458780450962063c201405997560c7c1ff8289066e056c3ca8b0f0d1900560098bb108aa2ebc2b482030402300c00a853b00de23641238adb007e19f4219878b0be614ac16d8441013900560098bb108aa2ebc2b483770012300c0fd858311b20eac31d8adb007e0bd433e814d00fe0b5c31a84eb07be0f8c04f8059175e004c5d8856906ee01fc16b863507c60f7c22a88d9075618ec275800915b619f401f8c03162a0054042405980262ec422a88d9075618ec5d7856900fe0b5c2758059099a2bdc5778adb0cfa0bd40bc8a1906ee07e45d581fb0d6e08bc08980890f8a201c2f3818f00f227841548667007a277204fc09f007a1cbc236818f0f8a149c2ed409f91b22ec42b484550109027624284ea810b19e42bb85cd054e0a34316407f80262ec422a80591ba6133457b8aef11b2002456d867d175e0dac7918e4703f2381408180d504ae19cc5d584011c36085c116829906720b4c2a783f305ea05e47678583013e0eac31d81671dca15a41bb833f1f66300c0fd8fc7075e0a4469e808500b22b6c1d78baf00262ec40048455007e053446c867d05ea0eac31d837703f22eac0fd8583161e2c5414286790aee00541538631051a025c18f807f029a286446c8455000206e400681ef05d62744010816903c501fe0aa872f08da063c16686f500fd02163858f370bca08a42ae8085031a025c04480811aa20dec0c5809d03a20ee407a83591e560fdc1e3823f038e0ef47dd8fe70c7e0f240a281ad035211347b080df0836077a044c1fb031a025c5d7856906ee1adc5f3822f06ae1cbc01e8679070a0e7401782c7023a00840f74085811202142f3407f82c6046200ac015161e236456d867d05ea0eac0098bb108aa07e45d581fb0b061adc117801d031e0aa4346807902aa19d4257831e80f3000419b81ef0322098a02cc0131762080c1008c0301de2b6a009c0130eca1dac56a873d03f22eac2c1805906a62d340c282890f0a0a8c440874508aa1dd202cc55b175e0ddc00987650ed62b5439e8b3d0a9a00f402c80790a7623641f7867909ae0c9403f866880f301640fd8b3d00261dac3b2803d165e15345d78377030e2b5439e81f91756160c46c8a190aee19c433c8325017a2ebc009876b0eca00f446c86790aee15341bb818703f22eac0fd858309ae297415985eb03c607bc175802103720a2433387ef0cea0c7c03c87e3079a0474117802e817b1fdc3e082d704b21b5c3c38097074e201c3f38709040a132203fc07d0e11016659e873d15aa29b416b845b00261dac3b2803d0a9a2ebc1bb81f9175607ec46c86710cf20acc36b8003012e0e9c18f86a10b7e0a22009cad50026119c1c1401383f607e45d58013169a18dc1a980e315aa1cf42c180590a760ba41f787af09ae14f415182ee80b307ec0fc8bab00262d3431b835315aa160c46c80c100121cf4071801303f22eac1a98b4d00b223640fd81f9175618dc56a86b7062a1834097812d154a093407889650c85016650c88d903f618dc56a858300fe160c26b8a5d01e201640f1407f854601fc5538a9f154614f431182ef08da063c05d82eb098215fc05e407f8406080460181fb0b0617ac16d81ef036e1b340ae81d302aa13d42368ac7031e01fa060c24d11160bd421e80d303c60614175833c817b0c6c56340bb95aa1cf405d893915ee03141a580c105361e3a03fc31b059901664b284a080272ebc1bb80e315aa1cf410182010ab6153459e80590a760fbc03788d909ae2b043fb843305ae0af4009813509d5016659e854d0ab6)) (q (ReplayFast.packedGroup 6 0x100400582190a820ce45d7836b01aa095c33982d30a9e2e946e98adb1fde0c3c06680c4811f02943328af5011e1dac2b740db9f8e3c8c6e18ba506262cf40898fb31a7a0ef40a78fe707b6083c1dc81ad0c7a0bcc0bd40cf96ce01ea066c765091902c60a780b0815f00245d28001015e03340678bab0856259c21785fb055a05d40bb40cf8f560aaa066c303087210745d780b3060e13f4174853b0c7609442698016818b3c8c0048e4701aa095c33987fb0e520cfc7e3800117561eac5d7836b0f46171c2b9857116ce3ecc0928f37060a179470782290ef6157476c82131dda07a430380c1857e05ea042cb3f164a17ec15681fb10120fac04240bd86360072057c41d008a2e940578283029601da057c14b174a2eac0578f3700021eac2008e1b1dca02ac1f98541083a00246e181a51c8e3fbc6e984fd05560c3c7e38baf1e461dac3b2833f06d60dcc19c8e050a8e16cc01e862f0a9603540618b3d04ae15ac7d98673060a383c3bd81fd0bca08a42ae821303d205ec1e08fe7077a08fc79f8f2b034e0ee41ed814f016101de46384fd061e1e6c3b2831b00ee163c0ce82eb003a00e405986150ccd02ce5d783730c5d02c63568d3c815f00045b3807a813f1eac32a8b6707f21eb45d78093052d02160a4879b06361cb4039404d8506067456d88c70ce21f140d98baf00020e0c3cd876b0eca0be43d1859116ce0d3c1f484c9010a0bac0fa8139058e13cc0a98095009a0a2400f8347019d0276138837c813307d40744089974a2b6c6e181a502ae0c1469e8de31bca1a54308879f0aa60e32042cbaf063613243e2813907d2017404a81fb05ee0e6a03fcadb070501ee4b987a28087189402181aa80eb2eac5fd826f033a02bc13b406f811a024c06d8baa80d31ec41544061854a0d24364405985ae0b445d8873d167a1f72022c1bf037a2e94187403f8326139c166400180022e9201dc1f701c21ccc20f400f94321a6417e40018012003c0fc87df09fa0002007c00f00020bfc5d5402b8a7e0112010c37b060a35442b5828b00c1003e004800f03f21f7c27e8000801f2ebc00780011756199456d88cf00422bd4000402195962b243b58307119e00f425b8bab0f562d9450c81d90fde0edc39a88a7066e239c49e86230de60372007c00115ea2eac3d58b6509fa286407984cd051219d403e819503a900060108967000200242bb800f050601a4015846f0aaa0d0a015c8d9001200844b3857700020a0c03487df0f3603ec1a185b700b1003e46c8021167e2eac1a9800f08aa119c01d8bb106662204144400f8042259c00783890f69003e010800f0b6e259c3da400f975600ac5d880210f5600244b38577167e0004134860d0c6e0934007852d05c21ed2007c02117560d4c46c879b0f562b6c01f800f0d1d01a60ce8583058a0e4403d84be80b300844b387b4805700841a988d914322cfc4b385830e7a2b5401585b50b6e016432b8525063a078c3b2810d054500ae004802112ce15dc46c8ad50cfa173404183510f562cfc597873d06a62864000858304d6071413281070abe0a2c14e835704e605ac3f287e70ac2123c24c82a90166078c07b80590b7e00ac3f7405985d6236429289650e8900860008009175e008422a847108de0b6c2aa854904d201645d88ad50bfa0b5c59e8baf06761d543b58765012e00f436b88cf0cf101665d5808d0685011614681e480432ebc2c18001008a2ec404c8021119e2b6c2158bab0f5608d42d285ad0a76091c0b181af031e01bc1bb82a90cfa123433c838500ae016413f81ed0725016626785df016210d402ac36108a100865d78583000201145d8809911b21e6c18d80590f562eac141802100a901660228bb1175e00042c1809911b21e6c18d8075008a2ec45d78001046a160c04c88d90f360c6c31d8af715de00242db8a190d9e16942d6856906ee2c3c59a8b15050a19e42bb800300d2173403f84cf0bbe02c4165817307420a6c04b8adb007e1a3c27982eb0f4213040c7805880ff00245d78001008a2ec411a858301322c542bb85ad0b4a23643cd831b0c760ddc587828500d2173433c85b70ad217ac0f1825509920bac0c782a90fde1bc431a82cb0dae11d4239864507620ecc049851b0306193c0c48441040e0c8a03ac07500fe133c1878045176218ec0048baf000208d42db88d914321b3c2d285ad0ad20ddc3b58765051200f43ab86790b9a0e1405882cb00060e84378809705d622740c687a101ee2eaa03fcbaf000201145d882350b06026446c879b063616dc0f1827909920bac5d5818f05522b6c46c879b15ee2bbc50c86cf175e2ec42b48ac1091a0a2433c8b2f096e1bc45ab86d708e6025c391843713c20a6a03acbaf000201145d88583013206fc1874069837e0c3a027c163023d0116467804508562eac3d58583035e063c29d83ef00122cf45d78377000201a40de85b5058211e456a826b0ace07fc146827f039a1cf415c804f081101a6022842b17561eac59e8ad50b0606bc0c782a9091a2cbc5b08baf0cf219f4564800114321724494857700ea16dc2a287ef096e16fc37880690dad01e62ed834080eb00242e68ad5008a10ac5d587ab0a760fbc59e873d175e0ddc0008583046a157c13581c50fee10242b3828d0b26013e16b810a808b28640048b3d0e7a2ebc1bb80010b06) (ReplayFast.packedGroup 6 0xb4c2f2875d077a3f9c10781e902f60f2431f8fbb0ea23cfc79580f50ef600946f18de50d2a1d3c3cf812b014d007e007801f174a2ebc214862b0c5e2eac0018045008325ec4be828911b21a3c26686e300ba23644bd897d0d1e16bc0a68289075610a43d5804104660cd417a803d0552063c166864902c60bea02ec24b05b60c62020c00111b225ec4be868f05120eac31d87ab00ee14543d585910fae01c405c8150803f3c8c00080ab0012391c702829906722ebc2148bab0f560dac0078f61164a171c143828f012a15ac19f8fc717561eac2b98fb3019e3cdc2a582490aba370c0d280d504ae19cc2008e1b1dca374c0588305004a0f6c3bd83b903fa069c2f28f2b0eba3cfc1de87510081000e0228009000607ec3d584bb04d5000e5d7800f11b201145d2800900060a0c2c7819d04d607d456d801f12fa25ec14481f30c2e130430982db05d60574133803d0d6e1cbc154801d0cc6286425580eb01fe05bc149401f95b60024141826b033a163c46c80010aee099c25b8a190cf20cd44f087a30ce2185c26081b3003a184c1758627003e05bc2e584ab027e2d843f4829511d605b2001cbaf0012003c791836b0006000402e897d12f63d845d28289010a3b946e181a51c362eac200800b0012391c767821907e6150419c800112e63cdc2a5897b174a25f41448179067e3f1c59e8b351f6613341248dd315ee1574044835504ae19cc16985e50eba0ef47f3820f03d205ec1e4863f1f761d4479f8f2b01ea1dec7028e0e810b25cc79b81791756391c59587d716c22d5c1478dd301123814035c33f1f8e370c0d2835504ae19cc16985e51dca386c5d5840100163b3c10c83f30a820ce42a5875d046e15745d2817915b6383c3bd80f51e563cfc3a882091fce083c0f4817b079218fc7dd8fbd1f66113439e83c70d4e18f469e83b9029e0f6c3e4811b0ad61d3c0b789e1034101765d580010482003c0018f61167a2cd47d98baf001200047918ee51b86069470d8bab0802002c7238ecf04320fcc2a08339174a05e41b5833f1f8e033c3d18f3716c2374c2a5808904920d542ae82570ce60b4c2f2875d077a3f9c10781e902f60f2431f8fbb0ea23cfc79580f50ef6381470740419f763f9c31f820f079205ec0f44003801e000c02e897b174a25f45d784290c5618bc5d5804500d6039c185897b12fa0a2446c80410d6a0b6c36c869a808300043eb828f12f625f414488d9075618ec0ac804116560cd417a803d02c21cbc15481090fca096c35b835680ef25ec4be828911b20eac00e82f5031e0aa401e406b974a0a24187405d80022eac1204003975e10a41438093062623640228ba515b6000c315897d12f6068c14486710d1e0f8c1ef80ef056605440a68199099e0172001cbaf08520a1c04a8093012e2cf47d983131c0a2e9402c8bab06d63c8c007833f1f8e01142bb80770a2a04241da83cb02c2000c391806b038a129c07b87ef066d01de00080ab0012391c6e181a501aa095c339829906722eac7b08fef1ba602c40c08e0f0ef607f42a7824904ba0ef43ae85e51e6e033a02ec5db0f89003e000800f0012037c0228ba500ba03f420a82aa80bb01dc0ce858f00120114141800f174a000404c896700ba07ec0ba808480bb0004155404b809601740824099801e00043d582aa80ef00045d587ab0556003e00480df008a2e945d7800f00ee10ac04680fd013208e203bc0af0012391c6e181a5175600043d58baf001e0c1c7f7841b06e610e406f8ba5019e0c3c79b8dd30ed61d94052803d0a8e3f1c2e3857304220cfc0928fb3004201265d7836b1e463b3c0d28e1b17561004005821906aa095c33983650672152c05882b70ef63b6403685e50452157410981e902f60f047f383bd047e3cfc79583bf077238141ed401197561eac2008e1b1d9e383c3bd8ed900da153c1ed83b9077e3cac382875d046e157410981e902f60f047f383bd04123ecc3a8869101b100165d7841b0166028400c800501161a8c40383130891003e5d783730836002406f8045174a003c141808d002201dc2dc814d082a027404c82df0cf610ec05a8af5099a1dac3b28547009203e42a140b58b1e177c401407b8b721e6a007cba515b600045d5808f015e231c5d28adb000219c431d8fc7067e3c8c1f98ee51d9e00247238dc3034a386c5d58401001608642a08339175e0dac0678f370a96374c3d5841b01660dcc06f80451c0a03540078f2307e63b9476780091c8e370c0d28e1b1756100400582190a820ce45d7836b01aa095c33982d30a9e3f1c19f8ba50002374c3d588c7083602cc1b98adb0b22171c1fe807b073225f44bd80c31e6e3ecc347856b0bca16e418282291c1e15743bd80f51e563cfc11f83bd1fce083c0d6817b079218fc7dd81c7078e18f41dc83db029e0c043a6400f818a095c14785b90ea619cc2b5816700060b4c18285e51c1e1dec07a8f2b1e7e08fc11b855d001e38147e380cf1e6e2e946e987ab0802231c7918adb1b861adc06d82410c1a27040b28d3d029e0f6c1dc863d078e071c1048fe7041e06b40bd83c90c7e3eec7d9873d06c60682007c267010207fc6a8874d07b60ee431e83c7038e08247f3820f035a05ec1e4863f1f763ef47d980b5167a15cc69e89c105c6003a062cf2307e63b9476780091c8e370c0d28e1b1756))) (q (q (ReplayFast.packedGroup 6 0xf941758aa3154e010406b400d943223643d589f1085a10940a087d901a60032011cba500062ec439e8001167a2b5422d859f0fee0084093897d05121eac18a87d7017e25cc4b38baf0c560b5c02682e90a7606bc3d784cb036206642d9848d09ca057418b82db02a6199c04980331432008a026c00300022ec45d28ad5167a1cf422d839902861eac3eb87f70042049c4be828912ce2ebc315804511b20e0c3388acb007e04f4026819d07e2098401882b5028e02f455382eb054a035c0b78040809b0084000801b12e6000c5d88ba515aa2cf439e845b11b219c43fb812712fa0a246e98ee51b8606942cf87ab017e34f40ab83550fae259c5d7836b1e6e3d847918fc71f6200247238e1b0786095c33982990672152c124804d01a21ad40178d51065e1394023840b05ca088476d84a30462019401d404d800600045d88b3d174a1cf43fb82d70042006c093897d05122b541c1862b008a116c2cf87ab11b22b2c09e86710732050c18a87d7017e259c02689f114320bd40a085ed01a6063c3f58747001a02f424187c505d6035c0b780ba809b23641448baf14320bd42f6818f0fd61fcc05e848300c60e5c195404187ae02ea01dcf2b0eba3cfc1de87510ac63eec7e78fe9041e07a40bd83c9048a11341e3863d09f5006e0018bb100022e940108967175e2cf439e87f7024e0b5c56a859f08b6011400480df083627344be89cf138e270433882890a4a00fc56585b9082a006c595800f062a07fc1418af702862eac01d80b70d761f9c3f98843031a0aa42f6809705de05741058061022d0086001800117622cf45d28ad5008a1e8c2b982410b2207ec3dc87b717560a0c0ce821b0dc21e14338872d00e5007e56a826700361a04064828880370c54133400f862a0202001cba50006003c00089670bf62bd436082890999003e001800f008a2e945d78021003625f44bd828915b6233c3478acb00820a0c046804d02ba017c01e82b10e3d006e000800f00061e8c5b28bab119e2e94141804515ea13f400f8a190036045449e404d92f625f43e985f30122065c1884041800225f45d2897b0512233c56d8acb15e6089410f817917561eac5b28665014a0a7c30484050cce076c190829b177a179c19384b10f32070a01cc7b90a4900860018ba515ea00844be897b05121332010c003001e2e9400088d915ea1e8c00f83810037236425b8a1915ea1334473801a803f286418e8b65175613f42218a8700d21fba00dc4ad0619000e000800308562eac3d582ab175e000c2158bab0f560ba40078045174a236400d8adb003e05bc04a83e503b200e435780210c5625ec4df803d05121cbc26687af05ba0ff438c402195b623645d7842b17561eac29d82e90cf2171c2b8839b035e132c16b818f09ae0a4415487ef066e1bc40ad80f71252244439b847b099a1dc4480401f974a0114007800300362ebc010897d12f6007a010c009001e00042bb8dc3034a000c2158bab0802386c0058e47174a011400d8ecf043223645d7836b1e461eac29d82e905420cfc7e38f610b8e033c2b981af051e04ec2658f371f66374c0cc856b00ae133c01080b10cf20cd41aa802504ae1dec339823d00da0ce42a785e504921d742ae83bd1fce083c0f4817b07823fbc0a68051018e17cc04981310b020f7c03c401f85122b6c46c842b17561eac29d82e905421a3c266878b029a24bc48d8087080a058439782a905b61ebc0c78589059a19240b184cf0dea17e421a83df084a015200dcbaf0852007c317862b0035007e00d897b12fa23642158bab0082066c347401b820200042158bab0f56171c03781af033200d2001c00f0006259c3da40038036163c0ce85270506000c5d788d9008a2e9456d801f0ce218ac4be897b0c761f14166801d0d1e0a9426880a9012a18bc0a685af0cfe058c1fd401f9b86069400d804500120a0c00780011c0a03542c7819d175e0234001836b1e462364772833f1f8e3d845d28e4715b60fcc3388dd30c761f14166801d098202c415280a9012a0bac0c0838707ea15043398339003e15cc2b8804d08520004592867105b20a1a026cfb305a6153c124855d009a05342d781630196088c25b8a1904f612ac05a870d128e0eec228404d91b20cfc7e380011ec23fbc10981e902f60f047f383bd0eba179479b82c90099007e0fd87ab04dd006e5d2800f0002007c0bc8bab0f562ebc1b58f2311b23d840048e47019e3cdc6e9807112fa25ec14484cd15ee013c00d805d174a05e47918b3501123814035405d96562d5c0448e0500d5013e0048ba5008a003c001801f0002391c46c8f23175e0dac5d580cf1e6e374c038897d12f60a24266868f0a12159402e80030012000400788d9003e391c7918baf06d62eac0678f37174a374c038897d12f61a3c2d7814d05122b6c33887ab008a01dc119833505ea00f4154818f059a192437a804e80ef00247238001001e23647918baf06d6007c5d580cf1e6e2e946e980710f56011403b8baf0002003c46c801f0012391c791836b1756033c79b8ba51ba601c44be897b0512133457b81791ec20c4c59a82cf010901de3eb8076810b0224702806a80e33b946e181a51c362eac200800b1d9e08641f985410672152c5d281790f560cfc7e38f61164a1e8c2b980b1166a2d847d9818104920d542ae82570ce6) (ReplayFast.packedGroup 6 0x114c3cd831b044e01d410e401597620ccc56a88810cfa003c2818414800f0024002828300062e940008baf15b6231c33e8015000e00141418ba515b6000c46386710cfa06740d986270002114c61083830ed61d9401e87a30b22130c1758a191272276c3f788e7037100565d881c908121f0439e8b3d10fa02340078503004e105400f8572801f00e400d4007974a2b6c0018009118e19f4002819d050619c43e2800101be001c5d28adb0006231c33e800505062ebc20d8671033a06cc3e2800108a630841c1879b0ed61d9457b8179007a1e8c2c884c305d6003c00087a3118e114c2e18baf0836189c14187ab0fe21fd45ab8571011602340b885ab00b6286425587030c820a52007c0b306e6089c0398159043a286410a817102fa12ac1d882950c6a01f4378868e800f2ec40e484090f82003c39e8b3d10fa005434885731656148400f81430a0601ec1c185c315ee001c24f812100962dd43e5823a802b00240fd87b902ea1492007c00117622cf45d2873d0fee2b54001859f08b6002414187ab04820e6409387e9000e0e0c0de8503003d001e0168288800b000c5d28001175600144638007167e020c1208bb112de25b4229868e800f00045d280031756231c0048adb0cfa19c43d58179000e003c5d78001174a000c5d58005118e00341b58f231e6e374c56d80091c8e114c1c1876b0eca00f403840079762072420487c10e7a2cf41cc85730036049c0a18b6112fa140c235846905120b6c2668315003e2bbc04081ff14320bd42d985ed01a61fcc3f2844f02b6072c32089bf0e0624640e18007177a121c076818c801f370c5d580091c8e00140008ba50006231c56d867d0f563f1c06f800f175e106c77281a51c362eac200800b1d9e08641f985411e460ce4463800d1e6e0dac2a58dd315b61eac229833f01663fbc1c1876b0eca005412b867305a61794246801b0a8e02c47d980c3030208a42b5855d004a084c3bd81e901ea0302007cbb1039210243e0873d167a0e642b98127003625f44e789c70a060a2400f800f03fe1b642f687f3016d005670280d4801b1eac3488b6717621e8c229897912ee1a3a002c00117561eac155800117561eac7e38003174a002472380150a063fbc00e8003002a140c0008ba517561eac0108baf00022e940018bab002a140c00c836b1e6e00242d485b11fde10a402c8f2301561eac2008e1b1dca3f1c6e181a51c8e0cfc702800501aa095c33982990672152c0068fb311b21e6c6e9831b060a383c3bd81fd0bca08a42ae821303d205ec1e08fe7077a08fc79f8f2b034e0ee40e0828b006e16ac0378093015a082c129805280432ec459e8ad507061dac3b285b2803b23640678f3700363ecc5d88baf06d63d8479180ab1b86069419f8e0501aa095c33982990672152c124855d042607a40bd83c11fce0ef43ae85e503fa1dec70781571a7a0d7200dc6570ed6006a006cc2108ae11645d7837301be1eac59e847d0902083400683d30d9616ac18481e70eee11040da82a4803310a43d58691013e2d9c5d88adb0b561e8c1c1815d068900565d78001174a3c8c0558bab0f56100470d8ee51f8e370c0d280091c8e033c79b836b002a3d8446c801d002a23645d7800100062eac067836b1e6e10a45d280591e4602ac2298e051ba60a6419c854b0032057c037897b0d1d00660048e471b86069406a82570ce6000c2298fef067e115c46c8f6106d600045d587ab1f8e2e942d581b702ba006c7d9824904ba0ef43ae85e503fa1dec707815702520c1469e8d510142006434c8081054a1d24088820a803b2ec47d8873d167a2b542b9845b0b3e19f44be897b1ba60a2405f83151a7a02040ab814f1aa20d540878e0504ae1dec0518673047a07f479583390486179479f82490eba1d441de8fbb0ac63f3c7f4820f03d205ec1e48fe3048a3f6c3198529089a139c1b3871b039d006e59e86570eca16ca00ac00900022eac5d287ab01be236400d8baf0002000c5d588d9174a1eac229879b063600540af806f12f61a3a00dcbb10e7a2cf456a83990ae6116c2cf87f70cfa049c00f81ff051628644be89cf051202fc18a80b70fce1fcc0c685ed012e010a00ac0031842115c22c8453175e0dcc06f8429174a00042d58309033e06dc0ae844100fe1d942d9803d0a8e068c2e3808b0752093a006cbaf037606dc12f85f680072e94001800d00022ec456a8b3d0e7a2bd446c8acb0ed61d942d987b90cd100360018bb1167a2e9439e87f715aa116c02280210c56259c0938baf12fa0a2400e800317622cf45d2873d0fee0084093897d05122b542cf845b0f561f5c01181ff05060034174853b035e1ebc265818f05de2a9c0e6815a801b00247238dc3034a000c0008bb1174a2b5459e873d08b61fdc0108127003625f4144859f0f5602fc69e815706aa008c14182570ce60a2c6a883c31c3609fc14681ff0fae259c5d7897306d63cdc7b08f231f8e3ec414c88d907060ce43388dd30a9600fc124800d002a1ad4017832f09ca011c0b3822105ca07f476d84a30bca00ea00acba500062ec456a800111b219c4011828b14322cf439e87f70042049c4be8289050607fc2cf87ab0fae0e6402282f5007a17b406987f3089e00540ad401d97560a0c0ce858f085623641c1867115960ad400e8261100600c40a3813d02de)) (q (ReplayFast.packedGroup 4 0x341fc85731656148431582e905021f14033400d83f61ee413585030a49002e46780050002001c5d88b3d00062eac3d583f905d20e645b08b570b222e9439e87f70482049c3158baf15aa167c22d853b001219f40058ba5000e2ec40028001167a1cf43fb8241024e0c1c007400b92fa003c144850308d611a416183150d4e00ac16d813d04ce02740ff800b175e139427384dd09c619fc01480130065002e261818f0552073433386bb03b60a6a003c005000e04dc5d540078002001c3d582aa800f001409b80011756000c0038ba5001a2b6c229830f0eca12343d18b610ed61eac2d98b351ba6233c3cd8dc3034a386c200800b0012391c767821902f22ebc1b58f611e463fbc19f80051f8e24b4058808913b60d544f082570e9e19cc1b283391c0a0042006c00100062ebc22b845908a600145d2803502be01bc4bd8289061d001e002813711b200045d587ab175e106c00184531fde0cfc0028fc71b862e940048e470f36246c6e9800d1e6e10e4059801b1f66001c56d830f010e1dac3b28d3d007a055c108856b0091001e5d78373083602cc002843905d2000c610845708b214ec5d28303006a005c02c82510bee064c1fe8796800b000c5d28001001200140038b3f11b20aac4b38577002a0a0c2c7819d05561eac21786e111b2) (q (ReplayFast.packedGroup 2 0x23640048ba50006001457a879b0002140c0038bab0d5207ec266876b0eca00f42ba4007811e2b6a002c001000a17740048007176200140008ba512ce178c5d58283167a000c5928ad50e7a0a8c33e800c800b233c003800117622cf45d2873d0fee21f4005819d00120a0c5d7800315aa116c002853b0cfa) (ReplayFast.packedGroup 1 0x1752000c0008ba680072ea45d086ad12f6000c5d2809b0921000e4be86ac8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808040800a000000040008000000000000080008000000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808040800a000000040008000000000000080008000000810100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808040800a000000040008000000000000080008000000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 87, 103, 159, 174, 205, 207, 219, 226, 235, 243, 250] 0x40808040800a000000040008000000000000080008000000810100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
