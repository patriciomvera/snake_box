import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4586)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xaa14c22815) (leaf 0x420740c815))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43b869) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2ec5983b)) (.fork (leaf 0xee1bc34867) (leaf 0xc758730c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17aeee2a4)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xba16c2984b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d61b435863) (leaf 0x124818))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2744d81d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x16e2cc53897)) (.fork (leaf 0xe61ac33863) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea394718a5)) (.fork (leaf 0x16626c49883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20238460881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 51 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 57 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16fed829e)) (leaf 0x1da2f45682d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61cc3585b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1021842f859) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15e27c4780f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d636c6584b)) (.fork (leaf 0xee1d439853) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822844f821) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1887092ac)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1be36c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b43584d) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1822e45b8b5)) (.fork (leaf 0xda1a432845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1942a835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e86c)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1aa1d42c855) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1ec3983b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2444788b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x181efc2a8)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b617c2d84b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043c841) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x202304588a1)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee2dc53837)) (.fork (leaf 0xda19431825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da39462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15b6af55c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 59 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1518f2)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1b21e42c855) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434867) (leaf 0x123816))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x11219b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xe619c32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x16228448889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x10e1a1) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b5)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13623445883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1722dc54839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15222414809)) (.fork (leaf 0x1d22e454889) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca29a)) (leaf 0x1762bc558a3)) (.fork (leaf 0x1aa1742c855) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e42c839) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22844c889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e62d459893)) (.fork (leaf 0xc217c2d81f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xbe16c2984b) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043f841) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee2dc59837)) (.fork (leaf 0xe619c31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2644a893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x172ede2a0)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1b21842c855) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61ac2d83b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21a433829) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842c821) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x202384688a1)) (.fork (leaf 0x16224447889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61dc39853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14227448821) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18bf102ae)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742d84d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1d436865) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ae2644b893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc39837) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x14620c11803)) (.fork (leaf 0x1722a452889) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16ced229c)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d893) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e62ec59893)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be35c6785f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d633c6588b)) (.fork (leaf 0x108a0f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x14227c4c821) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1857032aa)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be3746d85b)) (.fork (leaf 0x14622c41803) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19631c61883)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2744681d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xca18c22825) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c234467851)) (.fork (leaf 0xf21d42a835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 60 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1776e75cc)) (leaf 0x17e2c45782f)) (.fork (leaf 0x104159) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a432849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc53837)) (.fork (leaf 0xd619431843) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x12e25449883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023fc78881)) (.fork (leaf 0x1c629c51883) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bd)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19623c45883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b635c69893)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x103153) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 56 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1686c929a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1aa1d42a853) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xee1a433827) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22644a889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2444688b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1538f6)) (leaf 0x1de2bc5388f)) (.fork (leaf 0x1b61742d853) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23646b859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61bc35863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422744a88d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16e2cc53837)) (.fork (leaf 0xd619c31823) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ca38c62865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 52 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x150870)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21642a849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a433865) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x17627c4d88b) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1021842f821) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023846e8d1)) (.fork (leaf 0x12223c46889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1422744c821) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15787e)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15224444809) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1722dc5a899)) (.fork (leaf 0xea1a432845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e2644b893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a453889) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16bed029c)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1aa15422815) (leaf 0xda19416825))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x121812))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e62dc59893)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d636c678cb)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844f899) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1558fa)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1b616c2984b) (leaf 0x20238440861))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23646a899)) (.fork (leaf 0x20220430841) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x18e31461883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2744a81d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea19431845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ca31452865)) (.fork (leaf 0x16a2744c895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc214426849) (leaf 0x6b056)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x176ee65ca)) (leaf 0x1622bc5382f)) (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x17a2ec1e83b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43d86d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21a432849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2e45b897)) (.fork (leaf 0xce19431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629451883) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2b9)) (leaf 0x1822c456891)) (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23746d89d)) (.fork (leaf 0x13623c45883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x10216d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e26c4781f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f22e45b839)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 56 6 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(cycle h [29, 30, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb29a)) (leaf 0x1762bc5588b)) (.fork (leaf 0x1aa1642a845) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1ec3986b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xce18c23827) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1762dc59893)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x104139) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1548f8)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b617c2d853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23646b859)) (.fork (leaf 0x2022043e841) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ec35863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xd219431845) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16a2744a893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0x12c828))) (.fork (.fork (leaf 0xc214427849) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x173ee02a0)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b21642a849) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1f61ec3583b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21a433849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1722dc598a7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d6394718c3)) (.fork (leaf 0x14224446889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61ec39863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844e821) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18ff1862e)) (leaf 0x1622bc54831)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x10f1c5)) (.fork (leaf 0xda1942682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f89b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1822e45b839)) (.fork (leaf 0x1ca1d432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x1722c454889) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 55 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14f8ee)) (leaf 0x17a2b45282d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b62744d88b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x10415f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021c437851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1c22844f891) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x15687c)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63746d85b)) (.fork (leaf 0x14624c41803) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c631c61883)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ca19431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e234467851)) (.fork (leaf 0xfa1d432835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc53827) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1528f4)) (leaf 0x1622bc4782f)) (.fork (leaf 0xf617c2e85b) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3b83f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13a26c4681d) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc59897)) (.fork (leaf 0xe619431843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239471865)) (.fork (leaf 0x13625c49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x63e)) (leaf 0x16e2d459893)) (.fork (leaf 0xfa1742a84d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19626c45883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1101c7)) (.fork (leaf 0xe21bc3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10413f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e635c698c3)) (.fork (leaf 0x10c177) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(finish h)⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14d86a)) (leaf 0x1762b45588b)) (.fork (leaf 0x1aa15429845) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee1a433847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1762d459893)) (.fork (leaf 0xfa1742a81d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13a2444688b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x153876)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xf61742d853) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b43582b) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xd619c31843) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1706d929e)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c32829) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b627c4d893) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17a2d44a835)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846e8d9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c658c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1c22844f821) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x188f0a2ac)) (leaf 0x1622bc56891)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13224444809) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12689c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xda1a432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63b4758cb)) (.fork (leaf 0x111195) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a453889) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14e8ec)) (leaf 0x1d62bc5582b)) (.fork (leaf 0x1aa1742a815) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x16e2cc51833)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1be36c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15587a)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1b235464859)) (.fork (leaf 0x20220438841) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ca1b432863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa25449815) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x6a054)) (.fork (leaf 0x1ca2b452825) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x176ee62a2)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b21642a819) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x104a07) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21a432849) (leaf 0x123896))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744d81d) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc59837)) (.fork (leaf 0xce19431843) (leaf 0x11a804))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a228448889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b7)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xba16c2681d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19623445883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be27c4d88f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1722dc4c839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x19222424809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 56 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x168eca592)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xb215422815) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee19c31847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1762dc598a3)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x102139) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x154878)) (leaf 0x1de2fc5788f)) (.fork (leaf 0xf617c2d853) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043e879) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1422744681d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1c61cc33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 52 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1736df2a0)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf21642a849) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21c434867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x10218428821) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a224447889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61dc39833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1822844e821) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18c7112ae)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21742d81d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f636c6585b)) (.fork (leaf 0x19226444809) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4d897) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ca1b432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc33837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a452889) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f86e)) (leaf 0x1da2c45682d)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1762744d88b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021c437869) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1822844f891) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x185703604)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba36c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b435865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ca19431845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d432855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 60 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x152874)) (leaf 0x1de2c45788f)) (.fork (leaf 0x108159) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2dc598a7)) (.fork (leaf 0xd619431823) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d2394718a5)) (.fork (leaf 0x16625449883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1de33c6384f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1662ac51883) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2bf)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc21742a81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15626c45883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10d1c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10113f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13225c4a889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b635c69853)) (.fork (leaf 0x104177) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xda1341680d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1686c9590)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa15429815) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e434859) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1762cc5583b)) (.fork (leaf 0xd219c23827) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722844c889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17def42a6)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043f879) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422744a81d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x16e2cc4b837)) (.fork (leaf 0xe619c31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13a2644a893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 52 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 58 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1508f0)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21642a819) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f61ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a433849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea2d452835)) (.fork (leaf 0x1021842c851) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224447889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1cc31853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844e891) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1578fe)) (leaf 0x1622bc56831)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1b634c6585b)) (.fork (leaf 0x19224444809) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1a432825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16e2644b893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12620c09803)) (.fork (leaf 0x1622a452889) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16c6d129c)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822f45d89d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d893) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b633c6588b)) (.fork (leaf 0x10116f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x184f022aa)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1b23544c859)) (.fork (leaf 0x12622c41803) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c631461883)) (.fork (leaf 0xe21b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca1d432863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c234467891)) (.fork (leaf 0xf21d432835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe214426849) (leaf 0x79072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 60 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1776e72a2)) (leaf 0x1de2fc588af)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a432829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2744d895) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xe61ac32863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16629c51883) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bb)) (leaf 0x1e22c456891)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f22e45a899)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 56 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1696cb594)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xea1642a815) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xde19c23827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e2744d893) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e2444788b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde19c2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844f89d) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1816fb2a8)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xf617c2d84b) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043c861) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12581a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2844e81d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x16e29c4b837)) (.fork (leaf 0xea1b432863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1aa2744a893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214427849) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x151872)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf21642a819) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4768b1)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1722dc59897)) (.fork (leaf 0xd619c32863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d6394718a3)) (.fork (leaf 0x16224446889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x110a1f)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b3)) (leaf 0x1622bc48831)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f636c4d85b)) (.fork (leaf 0x11e23445883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x19e324638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca19422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1b635469893)) (.fork (leaf 0xfe1dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1d22c454889) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16f6d729e)) (leaf 0x17a2b44682d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0xced96242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ea2e45a895)) (.fork (leaf 0x10aa13) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d636c6588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c48821) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1568fc)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xea1b434865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d42a835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x15229c52889) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a6ed2a4)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1b617c2e85b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3785f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda1ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2dc59837)) (.fork (leaf 0xe619431823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da39471865)) (.fork (leaf 0x16625c49883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023c460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c23746a89d)) (.fork (leaf 0x1962ac45883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd219c31847) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10813f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644b889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43b875) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba15429845) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 57 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2865e78395005a13ec27980a1010606ba25bc62908bd12c604e81ae895707f404044a9932626640d644a78a42148c0d744a584de06ba24fcb15065e0e3224cc56f179d125e3d587ad17c5124643b887517c50fbe81d903d07de2dcc5e9448b949e29240d844858bc21062018c031179d11e65168bd488cb1b5c5e9444d9c2638a2139ce5d04e6397a09dca1f17a5041e083813b035911265198c71146111065e682eb020910fe81281f1204d0ed648e892d076a10ee61782ae8873117c627845a886f3d2c7af44359f7207bc7dd4415a08e1052214cbcd05d603fa1f3c3e720a110561f3904e881f2a745ea440d856230ac156440b900a2e94582440195421a7c1df43fb8e1e1b121facb03194a2c021f9c86110ca2f8a1f8cff30a4a3fd21f7d03b0bc640f21f6c9cf18d627321f3d04b03ea41321dfc3bf17990f3e44c889703590ee64ff83b8879b2e745db43bf8efa31cc3bf43bd912a22440d643bb8ff62c221dcc9fd03590ede4288c7d10a50ed6496837c876304d40d843ad904e31f441243a790320a320bdc17b17a50e8650288950e321b121cfc6f917a90e6617582b687130d741ab8198870f13cc27d80830a4206ba1c1ca2902ea28ba1c0cb8d11a50dfe0e488870f8a1ef21bec1f9056d0dee3b18bca86f328e41bc417b82f6286c1bcca3d03610d4e3b38bca86a32e345ea417b97a6285c0bd8a1a869f0d0c1a2c3e907ca06621a1c363051d0d061e183c9035d0cfe836907c84eb09d475f433784ea3af219ac2751d750cce13a8eb8862709d475b421384263762186c2131bad0c2e1098dd48613084c6e9430784263742111c2231b950c161118dc88603088c6e342ff8446371217dc2231b8508ae1158dac85ef08ac6d542dd845636a216cc22b1b4d0b4e1158da4859f08dc6a542cb846e352215ac2371a8d0aa611b8d44854f08646954227844e346a151c2271a3108a61148d0c842b08a4685420d99fa083410a8cee853b0834675429993ca2f52147c46d08b90a3642d8c6b10b10a2e42f87cb10590a2607f8bcc84eb3acc0e68eb4804f2f3407e80270201099655a8ab7035909865d18afc83830704417402d979e0e34016839484a720b4632882a8477348c692809b8dba026c5e9422b9b4207246d142239b7e1f746e0421b9b5e305c6d842179bb61ff46ee42139b9a075c6e742099a9e082411882371b0e082c69d8d4b1ab608246c48d6f1ac1082e6bc8d771a62303469942098476081612982371a9a08c469f822b1a5e089c69082230416084c10b821b0412081483d9079196108161028cbe84130824666421b8436335a10bc21719c9084e1098cf48417082c68242238446344a129cd4f1abd08ee6b98d60841b083466c81b519b508361068cdc846f35040e88d42846308641158d2c843308c411b8219042a083467f8d0119f233b46778ce919ba03a466d42378452343a118c2271a3908ae115822904463442115c2271a3d08a668381cf1a11089e68a81b91a2d088e10582191a05082e109820b19e5084e10b821319c5085e10d821719a9086e10d822320f241dc6574223840a32f210dc20919950866105821519e1082e109820b19c1084e10b821319a5085e10b821920ee41d46564219840a32ea10bc20919910856105820d19bd082e109820b19a1084e109821520ea41cc6554215840a32e2109c209198d08361058ccf041a084c838906f194d084e1028cb4841b0824661420b841608348399071195108361028cb684173314104cbc7198108165e18cb283ff0024631800a83ef0024630800a83eb002462f800a83e3002462e800a83df002462a800a83cf002461c800a83b300145f9800683af00145f8800683a300145f78006839f00145f68006839b00045f58002839300045f48002837300045f38002836b00045f2800283632f245e28bde835f2f1c5e18bdc835b2f145e48bda83332f0c5e38bd882ff262c003417b9312001a0bbc987000d05d64c1800682e32604003414b8fda001a0a3c7e3000d05163f08006827f1f7c003413d8f6e000a09dc7b5000504e63858006826b1c2400341338e02001a098c6fd000d046635f800282271af400141078d76000a07dc6b5000d03e6358800681eb1aac00340f18d4e001a074c66f0005039e003866d0009033e003866b0009031600386690009030e0038667000903060038665000902fe0038663000902f60018661000102ee001865f000102e6001865d000102de001865b000102d60018659000102ce0018657000102c60048655001502be0048653001502b60048651001502ae253800881530d4c00240a186a2001204fc34f000902761a2800481330c4c000408582fe0012041c17b000901fe0bb800480fb05d4002407b82e2001203cc139000101de062800480eb030c002407381820012038c0bf000901be05e800480db02ec002406b81720012033c0b70009019605a800480c302cc002405f80fe000202ec07b0001015e03c8000808b01cc002404380e20012016c06f000900ae0368004805301ac002402780ca0012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3d2c7b046fd9e463ce237ccf251e711b9e7928f3a8dbf19bc78642759d0609d236ece8504e91b6e72d8e6e8db3396473746d59cb639c2369ce311c891b2e7198e468413082471046c58412387a113c6bf044e355235fcd511ad10cfe82a833e8d7b414c19f46bba0aa416235cd05320b108a61148e088b2b08a47034209845208247054309861237c2114c6b90b360c341828595045236ea35cc3091be91ade1848df2867f415c19f43e7a0920f9a1f7d03907dd1ad681b83ee8b9b40d42e646b1a066173221fd00f087d1abe806843e8d03402c340467fa0121a0233dd0050cfd19e67d5867a886b3ea433c440f9f4e10d42078fb2886b10d47df46779e2a19ce24a8efe8cdf3b3c33b45bf9d9a19ca2b8cecb0cdd149e763866c892b0c4c24a85711d8a149c76a45718ae23b8a24ac4951de109d674a8274866f3a4c19b43359d220cd22bfce8d06650c4e35583130afe3a2c2df8e9a8aff15fc75446ab9cea1a9e73086a19c961a4671b868b9c4e1a0e70883079bfa0bee10b8dea85a7364416c42178ade085c18382fb1b66363c1694217842e377a2b7cd7b0acf35446b2423b99d208ea297cce704750cfe19f852f0ace418a297c52f20d50cfe19f856f0ace41822b7c52f20d110fe21f90230ade406221fc43f20591a0634090210ade405a340c43f205519fe33f901f0ade405233fc43f205119ee33d840f1f6d19ee21a8fc28cf319e42078fb48cf310d47e046778cee19e42938edc8cf315c47754677892a3be2339c6730cee149c76d46778ae23ba2339c4951ded19be33786730a4e3b62339c5711dcd19be24a8ef48cdb19b433785271dad19be2b88ee48cdb1254779427584ea19b42df8ea28cdb15fc7584337866e19b42df8ea08cdb15fc7574335866a19b42df8e9e8cdb15fc7564333866619b42df8e9c8cdb15fc755430985fe0c2c2ca83019b6e0c0217fc2171bc50b66336830905fe0b646da466d842e378211dc2a90a1608ec335c2a3042a0a742c446698d162f2a23acfa308ea3e82333ca9917a912c60e68bcf072a00b4258831a89bf169425481ad0d36137a2d4c5e50bc216a2255c1b9014e12aa332c2c102ae09122dbcb6f16ea2dc42db84fa89ff218c27f45b396de16ca1e6c1b509bd05960e4819702ca050a0ffc1ff0799198e0dc83fa880310045e643a183720e821a9cbcb0ec231b41a9456188e207dc2b086130c6d19861c18bd4818f0744063465f88322f4a32ec1cd12c1196e3af8bca8cb31d745e5465794562f5232aca3317a9194e50c8bd28ca3073418d464594362f4a31ec1cf0d6d105e20b8bd28837106c5e94639883a2f4a210c42117a518ae20f8bd28c4f075c3f9462583720202311c38d179d18860da802e86ab07641aa418383ae060a2cfc1f10b3d18660e487bc861f079c1874611872a2f3a1c9c393179d183e1c78bce8c1b07dc5da4609945e2f52303ca2917a918165ab8bd68c032d6c5eb45ff83fe2eda2fbcb5317ad17ce5ae8bd68be32d645eb45ef96aa2f5a07ec0fd179917b63c18bcc8bd306e436245e78efa2f322cbc1ff0c89165616e8bcb0b2e36546b08d8b1b1a365c3c98d791afa16522cbc5971ac216566b385948ba70b9c15c45d19ef2122c7bd45cf9c1a219c707410182022f322c4c58919f50fbe1f790408b9b0fbc81f45978b2e360a11dc23b1a4d142e2858d348b97080c28145c98b1615ec5f043cb9e4e0f2c794450383720fa428145c79cba23a472f45c59ef228fc7bd45c390de07cc0d885c183b206ba2dfce9905e23a5a2dece6b1cba30cc72f45bb87222f3a2dcc32f083116de1978bd28b6b2c4423245b396e22dd45e9832f09e516c62308c4508b516be59284a915f916b619785e109e516ae51d8a3717c516a65ac89e517a5169e37b83808b4b200440381ac85e30bc44a48bcc8b43064c157442d885a28fc5e9452d836a1a02295c811101606b2104c5a10b46084c11182291b7a08ac1048d4f0a56355c6b08d6a841335842968d6f1b0a08246cf45a3842e379a2d0cdf91bee168410dc21b1bd11686114859d9b720c14186859b842e3792114c2f70b36165c6c282290a5a35c22cdcd9b0b2e16666c08d771af236646c68c111b15165e1148d6d0b2b353c1138d528453089c2958d58844f0ad42c88595041b089c11485890419165611d8d288b23142c69b458999ee1a8c67c457f9d4a079c75345719dbe07647704495979e3bb41b38eee881f103c5e68fad092a3eba207cfad081e3eba2b7d0110932404a1f7c3ef17ad159e82e81f720bd14be83281ff20cd14b629582cf9aba0b3c28582311a7514ae165852904760a9a294c50b1a7108ee11d8bca8a4f2f5476889771da514362578386850f39741438e5e8a1734c41cf8d328a13362c6c687a90f4a06c2283cf211e6a3cdc282cf271e523c6c6268f108a07023404042c79d0e0b1c7444501836207440d744ff8d1220ba27ec1cd06be13f2274c9d109d113f6192831a88cb2c146498afe86f72f2c23a846d08ca0dea274c9d70361139e55584e596222c0a26fc7110d0e1a0226ec70f0e2206b21f0c3e1179d136e4ca899b08b9135e7f9852b1fe9135642a84d301f606c2269c851028a2152266c3e307b206ba265c9430fb62142264cbd716a632645ad44c795fe320c58344c1955a2abc0d644bf8f1a06c225ec48f08bd)) (q (ReplayFast.packedGroup 6 0x29c2526c46d17a51e963d28bca948f236463d88d68d9b1c64366887d144529160c68191033129062958afc94630d9c5e74a2f847e01bc1224a2b9c92171c7288e66902b19fc30d88149453077c0e244a584da1292512c85f0fb221624fcc96510a60ec24fac9f513f206b2511c9f90dea17a2510c5e1065a14322dece6d0b7a392472847f98d3a1fe450fc6870a592876457885d036114c62988be094371fe41e64a198c363f6a50acc3b0c711b5e36b81b093f70e7c30349ef828e215a49bcbcf065e02821e9c3d317c10196144806501f9232e7888f331dfa1d8a0f9c937119507b67068e0f03da07cc0d7478b8d6e08a611485cf1c3512fe3c584be93d72f3c197855d0c45275e5e783290c211f463e88b11104d1d1e2ae85ac8e1b075c0d8467b97a6256c329447588ea1c32297c52f0cf5103e23a840e8d6f25ec35b4527907e149a2b8c83f0ae108ee4bd823b0e8e39f22dfc83f0b7d1b7e41f86de861325ec1844389847625ec1c4422992f608a2336c97b107e08ec336475d92f608ec3ae474592f608ec3a246ab847625ec41f86ab1e851d2e11d897b0e95273611d897b0e8e39da2e1c97b0476170a280c97b047614022b3c97b0476159a113c97b0476089a3a1c97b04761d0c729497d84121b4a365c2090d951abe29786ae87df14bc1f746b58a5e1ad2340c52f0d0119fe297867e8e6725f4399471192fa1c4221ac475086919e623a8f9f0cf126fe4be8fca8c3725f47e642f58bea160424982f50c36165a4dcc7170e3609924dbc54309320fd24d9c197033606624d7c1af094e0cac27a49a9834606940cc499b89fe1a24431899a934320bc4cdcc791051263e79383e31e51263672e82851cbd262e1af8365033126265eb888f171a17da4c3c6ef08f11e865d287a08f2736343c98d8a930b18a41a14983847625ec28089818b9e11324bfca8d14e125c61f386b1082a25e2362c62f099116563338a8d087108264bd86c50b2a37ec0f08971041116562ca820883c307846f4497d9f8a1e8c7e3497b9b5e05646d8452f964a407211dc23b0cd214ba23ac475179d25e682d833e92e30c24114496d832625ae2c1855492cb17b407885e692c32f5c5c6883a92b731b409d495582fe05dc3294953964a1a7c29587ac809300c40248620929f16142aa46638de2198a427cb8b109d253657d8af70bed25260ce892985d61032490c4990b4a0fd248bc3271215244e592869f1389242e19e8650920f241c2408bce920f2a0c5e94905806e1882054c0a911ff10cc0d748fda08a2e4482148f9979a1bdc1df48f790be1f6442d48f590be1f6414648ed9712213a474c85f03612336303881f0caa04cc0d848cb90c22152461cbd5171a1bdc30348b987e23fea45bc1ad1167258c32e48b19fce3fe2457ce5d11e2397a456c5cf1c2d089e6b0822691570d941af884683c338340f08e0e907b20f45ea48a98a2a310428c48a38d721af2449ce351c79222e3ec885902962372440c7d911b6052c42c48778d3a0992439c5a50f7d217672e88f31cbd214e46c814711a5213e59081fe909b0b7c17787ec90970dc41b5819890930b7c15848478402080c0cc4845939232444e548439e9e3d5a40bc81717a921061938198907f3b041988ec2907b1bbc304813911b11fb628f87ec8f7f1efc30c483b8be2329430248398c3206b2411c823179920de0d88379106b25cc51a482385d603f2410cf711f0d135606180bf01ea135240fcbd512e619540bf89ce902f205c40ec3790c1120664b989ce902f2f5463886ef0fa520567ed8feb1ff51fce21681ae8fdb14745f047e791ca06c23f1c461189211723f0c7f50ff206b23efc697164a27221d8cbd5179a1bdc3048661076217b23e7cbcd152e1f3a3e9cbd506f206c44b986548f9f2f3437b869f0bcd1f0e36685e88f830ab460f82b28f7724743d947b7979a0b9c07e47b593ba27645f147b38fee24423d8c6eb0f161e223d7cb1f10ca21523d6c9c5139205c426a47ab896a12cc0cc47a395722f5a3d0c80f0f232c9457e478f8c1e30f41c945e38bc617c204dc09b17951e160ab856d065e16b462b84f08f070c8c3284779979e00dc3ba4777864e19423bacbcf065e15b431145b997a6178c5e9834508da16e23b9c8050b691dc61ba837703311dbe5588ab303591db6558876b92ea1972198c331179d1d9e7a98f688ecb3cb47a147639e023c5a2bfcf011e39149e2bf85268ec3398c73b475f9cc639f23aec7431c991d5671c8e4c8ea338e472945c38b8638a21c4c3891c091d366f68e048e970e246ff47499bda37fa355c66d0cef19dc797466d8cda19ce3398f188cdb125435583138cda0c4c7644495892a3c0a355c74906670ccc3558e8e8e931d1c353c6a71cf11d1e3a286a18d4239923a2c7430d231a4472747438e861a2e3458e3a8e87170c341c6831c55170e2808307860e3852280c38905f70bec70043898ace085e10b8dee805f003c00681b500aa0e2401743e387c627544ef83d90a0115be43681ed0b850fee4ff86cd0372222437983fa844f089c16ccd7d05b215bc6c94567844e10fe16985671afd0fbe21f83ee8d6b10fc35a46af8d5e1ad239fcfef20011cee7f88ffe8e6f3fbc7ff47359fa23f82399cfcf1fc11c467e78fde8e1b3e7433c470b9eea3e32384cf771f151c0e7ba8f8a8e03) (ReplayFast.packedGroup 6 0x1d2a4e6cd4f178627322e1cd4f1786170a280cd4f0a01089e6a78226889b2f0c22647439786353c3a1497d978625f2104cbc304122f467188e4687cf2f441f3441597a21052609cbc91e8d30465e18e2e981b2f0c7164bff97923d225f9c91d17ae2e944478bf297f72a5c4a94bf3901e24e44884bf1891e116a3f3c8e30fcd00de01b802e97df00dc5a546ab952e244a336cbc31792353c336876517b21aaa4b8cbd10d6a25c25f6cbc31a9e38d43a2875f04762fae1398e4897d339a471a875497cf09f45f04be58d3e2c9442a4bdf8ebe2c7a5eec897156e2ca25edc14f16812f667888a5c97a3410c496904497933cf45e48f3d17aa27a479f4bc997a60fac79f46cb978638bc36545bd9cae16f2142c285050206ba5e1ce23040e38925e0c0b50d3a2eaa5dec4fb183213da5ddc62f0be520567c38814976f28647f549919322265c0d64bb58ec22dca5d9c32f0c211fe638e89970ff12ec619784f0975f0b9c3e04bad835a27d432e4bab89522112526ca0113ee279452684628acf353c2b38bca973f256c78f4815884e20522b3c567044e1e4c6bc4b9b87c60fb2480c2f11202103247dc92111f60aba5cbc029008616ea399c4690e652e560d7832d070d2e4679384cd1e512e2e58f8b819cce39ea5bfcf270a623ca25beca811fad2dee160837c969f2d3c2fb4b79829a13ca5bbc65f00e2108258fcb1f06692dce58f852696c32c7c19b4b59963e1b725a8cb1f04e919b658f866c8d572c7c3554b4f990e17ca52dc71514b52d2e029862094832c945204b49979a016c4114b4782ae0b04423808d047d2abe05e80b90d3e2ba23e4caaf0f912d160aa852309f1224e73585bd0b8e224a5a0c5e1047d2afe24c8abf0f4613ca561c6971585222e4458c7111012cfe5ea89731472112259ecf2713be3ca23e7c7cf12862f3259bca7504a525a634b886310a91b5e5e986d702f51dbe5e98a3912d1196e05a80b90fea1f1c3ed876e820f041c32d4b31910e22240d64b2f8f96238c42f862696532f5c50085f6963f3a244908e86962b380c41cce0d1c1e309c6fd476f8ede20e2587c3390ca12c2e36785e894d729ac518845c960f06bc252809315f729f453f8061018d2bc65838c8115f92bb65e7846d065e00b2574c52b10a12b7659283ba905b217c3e6882c92ef25dc5ea4a0194022f524b4c9690cf50f3605b83cc95b712a43fc473388e22f82388cbcd152e23e21e6c5a5079918ae5e9862b1812108236dcb6d0cf11b5636d86d51cba397c72a8c331c9119e65eb85ef191617ca0b2c14f02c9186e33c861a8ae319e43884335866a15c230dc61b0e6519be30d8fdc8b7f16fc41f866f1e1d286e2df8f0a92b716fc78444359f3610d24aac669038124b65c88bd4924324b45e549178aba24822dccb710b710dae1b583e5122d1db62ae8499100a119223ac9fd0ed90db61b684748e1b1a6450d453193aa13344ef870c89af3fcc7fa84d70a6123b654a88ec82ef05dc5e9817f12b6255256ac78f179d2a7635b874c87431b3c37a83a092f32f340528100852701d40358bd50526199c4bc8ad5053f0a7c54e4ad592f20a4c148cbd5082201c403b806b00ea199c1c4824305222a760808a9692f30a4c47ecbd508120ff4456c667151a11823eac5690aca2f823c5cb8d0be11dde38f87359272223c3dd444988922f5223ac4c31215109e7cc843485270a4c4ca83fd08661024149829b94622f545eb89e5171a2b1437a845d095218bc4488ab70bed0a4e2048411086601c403b806b00ea0ff43ea829b00f301e4149438995a62f5a149c45d11562f3a03cc20717aa18bc149829f17ae2b4c11e89e5171a2b1403c85f70caa1bd437b85cb0f4609944bb8101036a113c3bb819885372f5447e83fd00d601dc038842f084e10cc20884090faa3e3c7b18e5d1e7a29840338e2305360ff4219841108121f545ea8ad508662f5437b82c7958a2f5a14dcf1117ae27945c68ac50dee35e47f18d4f044e1adc3c58e2f0d962b6c31786290c3e185c8178ad3200638d41218a9d058e0aec7208d61053637a45f08a670db60e244c18e7309ae22b413a8e2d1dfa38f436f8e570b7a1d4437e8e7f1cce0cdc73d85bf066a3c242b88f1f1e0a3cd478d8f491e621c047a387031eba11d47b88f871f3210d430d87350e6e1abc1f38979082a1ac433f8ffb1fd63f6c56b8fd295b72f54312845d15a609045e78ad9829e262a56bcaab16da17ca56ac06b00ea2f3424787e302020a445eb8a7f15a727945b88ad190fe2582562cbd513ca2e343044abb8cd2188a3e8c6870fa11f263e4861892a7254c489483b90762f5a4a9c97512a51f5655d87d49587218c42b47d597ae2f544f08b8d0caa182408987d517962b0638e83bd12e91f565eb8b8d17461324132871d17951efe3ea87be957b13d427d81590932209a55dcab914f22f2a55ccbd513c229c4558cba317ad2a8e5e6805308812a862478466953b0b0412144c18982131a544c4750e212a1677e8f0494cf0f741f08be080cf299c5ea85c517a50186030806704852a0e7c18a81937e3e542074429979a016c2144a7f80e201dc1214a7d80da01cc1214a7590c623a2533cf7908663dea530cd8d1b1604545e5879317990f8679383e11e510f767948f2707ba2f3a52ecf27189a3ca240cca8d1031296e5498a5994f2))) (q (q (ReplayFast.packedGroup 6 0x2ffe5ac86de8d772d4436f43e787ce1aea35cc3e70d711c065ff870098cb2ffc7ae4c2d97fe3d6a114c22918212d867408b60981b38646064abd982a2af2297c52f17ad2f764f68c2c882b278c20a4769816a1da2510cbdd17ad0f3605983cc90f7008400e8a208f9321ec3e448fb840e23ea3dfc7f50f7d25560ac895486d712cc1b54037832200da40acf7110292fbe027811b05112dce1b28bee8957023425549cd939a2dca5f7c18917dd14de29b8535035d2c7e49c8879122108ee11d8b1e98c71c6438e81ac975f07e45d74c61889a1d422f9c359097914be5cc8b690be50fbe33f852f07dd2b1e1a083928f4f2b1c3d348d78fce235a62fc57f150131767998c1298b729142e94c598b8e399a62ac46d08c5314e4c5890498a3250c6bc4aaf92862aba627cd8d0236362a60ac4fb182a13d240ccd8b023a2062626ca45055d0bce17980fc94bb19bc7f541ed93aa0f645b981ed12c61d82424cf271e522cf442448cb982629744654c2b85ce2dea60fc5d70a3e13d2480c90104e6399a557c7db155d2fce0eb81ae97db2ad41de89ef04c92fa673f8b6095b7385c6064ac99602328457e4abf97ae2aac36d456f8ade383a540cf311825266e2268e3e92e32afc5804963889a1d52436c28503b228720f6ce0d1c1e07b40e8886c920338fc7248a2b1ca22fa245bce7b163d206608f8be08f4f2b2409d4733927223d22a2c9d51031041e5eb81070a8a26e4367cba50cc70a642a3c98917a915162a58547020e103436782df0532198c615820717aa2e344b085e516da15145d187f90e3222da2a2c53d0a8a13ec28f85810aee15242a387330f4e2f8245bc26509911b3e2a58547081a0bc436747a78bba15845e746638a96151c20682f1183e16142c185450a7a152459382af12420b1436782990ff60bc447a8bd5171a1e9c5ea8b8d1336205c33385950b9a198a3d3cbbd109a1ccc4ca8a8d1876205a399cc45179d1b3e5e6869f0e222f52331cb6d133621ba322c3bd0cc5041e5f9810714f2241c5eb85490a96151c59385850ff612dc5ea8299081a199c1788b8d167e23d432280bf102d19161788a7503621a5c42a450785ce0ab21bdcb63107505de0d6813f836a137a083cbd7020e081c5ea89e50a8a14f461589610bca2db427d8bcf027e15242a585470f4e1f3c2b08c45109a0ac209fcba50e69041e2a585470a0e2b6c60f87fb027e2f5c5ea89e50a8a14f42a48733020e079c0bb85e516c62da460b815909fe205c5438c91152a0fcc1bd86451676224444a8769095222da322c25315c22b94594417783ce2f5460f8bd70ff627940bb8c4918a105de5eb8adb027e2f54399853d0a8a041c5de81e70a4627942a485470d9e306441d817715da2e540e885950fa505de1bc8bd713ca160c60f854b0a8e2c9c32286d7027605da416c8910c331f6c30c46cf983e2c9c2a3854b0a7a15145eb85830e66041c5e7837913ca16b432286d7027620ec0bbc6cf02ee258c4488bc10359079e5ea81e6820f2f5c60f87fb13ca14f42a48b1113362aac5b6886f189e2aec41387c70ed22e3441d85f315f2105408347338ff6152c2a38b27144a3152365c7fb162220b21bdcbcf17aa0de40d8847903a204c41bd80a0827f04fc2a585470a0f248448e82ae827f307c3fd8bd717aa27942a2853d027e13fc624815915c22b9460b8678827f2b6c5eb8bd513ca1e9c2a38549183e313409f81e708b60c26333881683cf2e345eb413f87e23f4c7c785831e2216042bb8c1f1bd20c2411486cb182237ec70185cf1c2e303472186d50ff640bc5ea85c517ae27947b185450a7a15242a5854703ae217c5c6813f0bca2dc45b18b69182e13ec71a815912aa3f8c28f85211c7a094c41785bb0e66228c2de8bcf1dfa188c5708ae503ce2d6423686df09923d346b085070ff624045f245079af21d0c3a28e691d022fb45b08b1f12b63c1478f85071e361b9c5ff84371eb61c0c7b88a891f0e1cdc2138a191fd63fec4b886811ff23f9c7eb8a811f063db47ab8c131e623ca43da890111d904fe42f87fb0a96151c5938c53027e216462ac2f112721032629c25318a32b8457285f2989b2f544f287a70ff62c44416899b16da21bc22e846d179d2b6e2a2853d0a92152c2a3894e928311b449b47a7974626544bf476981662b6a322c7fb0c8a05ec51b8a3b0d1231243b48b0d16261e9c6188be305e225041564c4b90be1f2c417498797aa28f44c34967911a259a624c8630d1220a23b5cdfb0ed5309e103888f184d3116244846908bd30ee26a87de8f93202c3ed87c892cf1bd4585476b8e9630e22e6c90714f2117a20ac9670ed50fbe1f785cd082930e62e7844c93df1b3c331486f8ede1b5a436c86d10de06c20a5c14b13dd30de4b38474850b39741428e5e8e672f3c3998aba986303c407c8854983f307c29e854517ae30bc14c8c30986b05840c14c3395ea2be42f74c31840e2e5a617c157182d30b65d1899514b5307e60f854b0a8e309e16082ae972f25845ea484993aa06c215ec2bd1091228e6c58a61172e06ba20ac3e7082a228a358c6b10829307e29e854517ae055c60b8bf3053226e45d28c1f16be0d4260fc90917e5305e2f28b6d09e5260e5e18d4f130508ee6a78bc304751c065e48700886f2f2421b475d9a9e2f0c3ae47459a9e2f0c3a2474b9a9e) (ReplayFast.packedGroup 6 0x2d461048a9d0daa273c5a84c2d9e6e30b2632cf3718c91c0679b87009b033cd463246e794361b9a6bfca1b1e4135ee4ad86e696c339a45b048b79cd222da114c2291c812a761148e42841308a4104498393061d5235bc9831c7d159e2b386b6844f089c54e4831818a20c23d8c7150f61346668c8bce9a4334845eb4d2f8cce34ba669ccd317a52eb64c88bac8eef2e9c3bb4d419a822f526b2c7f506fd0dee1bd8bd69a0f18a46834cf999f22f5266dc0e719b5170e05e85c2969f2d3c5eb49ef93e627ba418ca750f9620c24d0c6d51341357e1f289a896a32fa45a849a193422d426aec363096d35364ba89129a8b26646a24d4786ca2d2a3b9cba515561dca6a2c69b0799350e132862f08c9273e72485c71a0123361dc898889570fa425542f3979a123c17940a98152105a2e0c9cf11990bce5e6805b05e5028e5308c4f0b821422043c08701460fa410886249a831bdc5488606939f273c4e248cb91962a0269fc20712c134de009800d051d31765408c5d17b21d8a69ac32509e534ce4a187db0b4d34c64fd8b4893df22544f74d2f8dee195a242cbd3011a1212696c48b17a934865c683bd0bed347e5c684c8958725a463d8ac29a3b1ae4316833e8f4b36346c58a610f4a2dfa1bfc7db06fd346e1b784bc9a3315b45e9832f16f211b43bc834518b1345e588825289d313a45f14d15830e24a209fcab504ca2adc09f4d138d3e250c6864b85830e0e621bdcb8506f534465558464929318a44a44c4d9bf6173c68449a199722fa23b5c2c11899101e3b58754880b101c202823e925724ac03346f98d0e2682373c6e70df22f6478f4d0f8ace1d223d8c69f12862a4c4ca87b10f59343637b8a970f1129664f08a589a1729846278bf30a1134267018ada918b22fc46288509a0f064c6134d0597ae2e944b64d03964a26545804cf586b633d262fcc5f1ead340672a8e6a99ff313c4364b2f8fb22cba566cacd0c3133f61a083c099f71b1c0d849cf81ea273a67cc6f715221982421c5c5108501be5e98a7f012601bc0634cd799ae2f5a67bc26515f933d62ae896a99e712642ae8b04805700ac1c94cf18bca3272083c55d020e1552677c03d14511f863f0861899db05640ab83ac99d712bc2a587f299cb31245e54ce38dde28f451a4ce1932a1fec592885c975b06b44ba8bac99af2aac66b4cdf99322f5266ecb2512d1336e5ea837912e6278450a4cd98cb606b266bcb6f193933561b18cb299a70cb4216841699a32f541de8b8d13f1261e5ea86ef147a2e344f28987158910564c9841497bf2f3c1b18bde999f01240cc4cc5968a30f40ed45818b021fb22d4c5a917ad1f5e6628bce8b8702e43eb423b8b8608ea042c71301091b5e06786d6993b2f5c3008c9d0bdd259e4f3896680cf019c7bc4779979e11b43bc44e58ff613925d8ca050f8516ce2f28b710b662f4c62b8bb0999b129c3f94ccb82ae3332374cbcf007a332a363c6c70dd133362b685ac87a70b141e94cc399862f4a4b6c96d17ad332e1e48ad49257075c2e8460d92561832664cbd3065e121260ec921123a0aca3f9c51b183a145a033cf7b00ce1fca663c973138e27543084cc597a60ca44eb809f0c55330e191865e90e72f34247805b00c91eee257862906de1eea3ebc7d710e533065eb8cbf8f16328c4c44cbd96de18125d9cbcf0aba2eca625c927189532263ae8c891769177e2ef81ae863b0c745874cbb835e0cac1c3423b847622da50acbd5151a1122037c06f142931665bb80a0942b2f4c03b8a1518b132e671e8e571125316603b806f083530d619784228e8706bc2528c3488b7017c22d423b8ace1adc7018adb1c7e1d0c62c823a96932f342478b48996f0e7c30442f3979a029c17946e98dd217a25efcbcf08da27aa4b6c88f0bed0b8e30b861f17c1045e5e684a70fda01341718117051108ee2b386b71c062b6c3a4844d120238d43a2823b17d62f7a3ddc55f12d9177e253833b0a35076e0aa852309e9021649f87ba80fb01f427a807f00f6076a03ec08500fa076a1e9c5df0ac10f4619d83c3078109f672e8e5f050e0a1413e83d107a532d6365886e96fb3e0c5be88b08f172f5c447878a99670674314855480a306bc1a08051078122c67f183f1116132c60af8516995f05540d74cad82be148c4544cab974a2f5a654ce6716c111a65da846917cd14de6c68d8b023614da653c7a315f914de5308537103131e64ad8c7892e3159c4b84ca19e6a1c023aecc6d0eba171c5da4971953a2b6a42ec97115f915be42e898d0add0a3e1a2828e951f2a3c5c789450bfd0f9e1608847055d0cfe1f3833e81f71f7c34b80fa993715140d84c998c12324423c4c93822e0c3a40cc8191b19323e7c1843496f70b945bd4c89915e1422643cf85086932167c3895b18f23dc2641cd8d092e362a07dc0fb10ad1af634b89df10891ae635c86bc83db3bf45e78a8118ba3c9c79481ed0ec528ae51588b6930f32444c34aad86b22a8220acaad082931f6113874898f33c7c63bcf3518591c465e6869f12861c42480ce351c7a1d444804c759ee63e1a636ce35139b1d145da8beb13991b5e06280bf0dad259e38b896698d728fc2114be79cba397c1438be68adf15bc7064645817602cc3224b47802a00345a3465b817a224432d4165896a08040b24b5996b216fa5a8cb510b7d)) (q (ReplayFast.packedGroup 6 0x225444888c510ee16ba336cbcf17a60e9c2d0832f08da12143fd8b25112a224425483f50932225444884a90ff62c945ea8891191619b40da8365077a0ee42ca89750c0e17044aac8bd11e919b66e18da48b4318a4732450d858216821d3cbd7179619b42868cab0ff62c9449c87350e2e26e42d7840b19ea1f6c1d3450d9ac2159c71a82291c8e32e47398be90a1a19b43178c531dfa2ffc3fd85cf164a2f4c5e7832f0bc238f46fd87851bd2343c6c989551a06265465388a292ab3d3c71284370c5e3e3c458c3f11dfa400c7e98fe31cad228e5e9846d08ae116471647b18fae32ba336c6290a1b14345e58bd3179e19b45d2880f0e6a1c6c38b89b908da2f546d085af171a288426d466d97a62f3c2f087851e9e35842b38e350452391c739897d19722fa471284370a1a2c945e98bcf065e178471e8dfb1bd2173c3fd8d0f1b2611b4336848503f21ec44ca8ba307ea2174653849902aa053c27d898b0a42127c5768611126e2c1c0e88bd5124215144aa47b19e9e371c7888efd1e0a3c6c735466d8a1a2c943fd8ac31c923c4471a8d611c8e38f47398dfb1bd2343c2e78d931dfa3c1478d8f4f0ace08a465c8be91b8e25f4712843720062f4c5e7832f0bc23f4c5e5846d090a39ac4ca8ba30f623f8c1fa885d194e35e41f8849902aa053c27d8dd9131614847ab8aed11462f547b1886d00ce19b47b688b092ab29d44aa4e6b97aa400c1f88f8f164a1fec5618fd31ec63f8c474448597a60fa424248e98e163d3c7278e171eae20845408dc9125514365e78bd30bc21e145e78bcb0a1a2f543bb88e917a514365e7850d1cd523a61a18a010aba12bc2d68363065e11b455d891d19da2e9457089888a1b2f2c5ea836317a60cbc2ae846d157612bc3fd8b2507a616b40ac887b0bc233140fc859515da14340508b07179a0744490869f09fe20bc66388e89cd72f3c2ae8bd3065e17845e58e650eee1fdc399893906860d8c2368a0117aa2c942ca8b8d158620f40d889730caa34b420b84af01260282732cbcb179e15745e9832f06c60f4c2368bd50e2214363088bd315da17842578d990a1a316404983e907ca105c4d480ab109a1032731cf8f1c2d321e3848c869cc3364c5c5874b189e0a1272dcbb51cb2287467c8d789cb338d45da8cff1399321e2b88c8f190d395e7a788149c9f3d8c3858f6d1bfa385a725ce491ca22e2c2b78d929c8f159c6264e4597ae2e34722473b9fc6135c39d4e4593ca17c270acbcd05d621ca68ecbd7171a0ee45a74c879fc63f4c1f88e149163208464346b58bc23312340cfd71ff622c435a86810d62347271ccde91a1e31f46b18e391af138ee314862f15e134c65eb8b8d1a6138e64f7813e9a6338dc5eb49c18e32296240acf111ec620545ea49bb97aa2e344e089bb118634c271bcba313ee2d3a1c2c38506a937be52e88b8902b3c146e38f1b0e1637bc5448f570e6e2a043578dc9167a0cfc49588149bc32f545c68de099e311946788e2c9c670e7c66f4ad195a22f5a718cde918fa343c6bc8d63128f0fec09f4935926a251c5f14b7d85e227e21f7cb7d07dd2a1654285049c5f2a146d44e2d9622126462c4e2b8f462622714c55d0b6d389e7b18dee9c331c2463a85711c311cee39b873a9c271c2463a8e16990f1c2c3b38571190e3852708ca7d11ff105c66988fe91731cfc709466f9fae19bc70088b90d5e384240ac8150d61389677e8d7a9c4725d44614def8e163db45448def1c331cdc213873b8d5e2edc19f8ffb0e75385e54484271c2b1cdc5db8e138d5e3fec708c6b90e7719fc358466f8cde1cea50cca190e75380650c8fec9bfb3dcc7c4470b9ee21c2a6f7cf711f11082610486d898a7082436a46afa05e1aba35ad02f0d691ac681786b094fb026c2f448cd801a314a418c8cd17ad01be073883080c3018453e806e97631c645d843d186b20f4267ac0b9017a1f8266dc4af19e916ce5b785b28f070f943c14a6b8186336a420c62f14d51ade4b886b6810f2f4c5bb8087108136ae4c58daa9bdb36dc2784deb8b9e08ea6f3c4af19ab161466a4de5947e337a656c58f1959378e59e8a809bc31bd4303411b979a013408d84409bbf24f44764c5586b231526eec6950f1a343266ac55d19a914166c0850518c91ea66c687a91b15376e4078b25159137667248f111b9e2a043d2875c9baf20144dc8dd09bab212c6674dd3901e2c7a6e8cab704ca12a450f4dcf9e0e3c6c4654dcd804600845c84dcb819e039c4244dc98032006c5c84dc79dfa30b2688cba51a2100ae022802a9b8b1e9463b42f385e606626e1c017002a262c1474cad995a177a3c1c35f0f0537065e783591a3130b67828c2c96fb3db45be4dbf8afe3172616cd7f185936e658d8b0d160131e67888c789b6f1e8c2a0849908c936d62b68bce8cdb3bf42e7866c986b178461a4db385322d7a6d8cb45172936be4e78e3519711cce3fb87329b5b2f5454b88c287a3163c02d848f07a136ae0cc8345161d2e465c88bce9b53328428287009b4f148c0b085129b4b06643d5814f0b5930b663b8c2d0a0916ee5e783c3065616ea6d1c2f1127e0ab26d0c2650f4136662578bbc924b24945f14d9398c22e2c45b8d8f84e6363a5bdc18716f5364668789629b1f39244b14227844e2b6c606883918f926866f489718b9e25c24bec97d1341) (ReplayFast.packedGroup 6 0x26545d18a790df11ea66bc8e35150207b46e48b3d10d91d2e3a58b8b0f5233fa3c2c7d910ad1dae7e98c868a1b02a4286858117951d163fd8b25158626545d187f913da2a345c683a104ca13246908679112225d44598bad19c6282c0d88955146916063fd8b25158626545d187f913da2f545358987171a2a3c1d081b104ca23d4584893316262c342d58a1519be25d445e87bf03590fbe2e2870918ea2a242138fd307e228647f18bb71ff63d8c1f7450d979614342b0c71117a914365ea8b2501522f2c3a289e5095e18a40c982c10a1a157c0ab82bd0406080469f87710bca155427c8bcf188a15842c047458e8a351455789ef152e12a46a681ac8e8b35e405485c50b9e3e3c7e98d610ace38d41148e471ce625f465c8be91c4a0a4c7a684371e2238f46fd8de91a1e364c6e3870915122f3c77e8f051e361a047ab8c75084e0fc47e98fe30e6e2edc7b18f8f1eda2a0c20046819e221d12149c2930d022aac0548b6d164a13944c9899905322f543b4c3bd12c11a065e582930d0218bc3b480a913da29e44ca86f88ed33f8c3b48681052618bc59280a917961fec6a28bd513ca2fb44f78aaf0b5d1da634082930c5e35842b38e350452391c739897d19722fa471280a91e2235e47c783f10bc23f4c80185671c6a08a47238cb917d238f46fd85cf179e3bf43c28b9f1bd2343c6c98e2f1e0a3c6c5ea8f630b8a1c0c54487370d5e0cfc358867f1ff62edc2138821150a1d166e78a810f4a2732340c29301522f2c3408a7913da26545d186f9964a1fe457882650e3229c45468bd48d033f8c340466f9fa62f547b185c50e0620847b68a89084e2a0c3374681852635840548f111dfa38d47238e3d0b9e39cc6fd85e1179e1e146f48d0f1b263c1478d8567045232e45f48b9f12fa389471787fb0d022a1454086cb130e1e94424874518a223d2340cf8f07e23f4c8018bd51ec6171438188211c2d135e64480c31cb10a4e5ea8bcb05261c42200cfd307e21a02149cbcf17aa02a45e5810705262f2c0548bcf020e2f544f2862906c61654236898511f6135c69b83e51352103417884010df10a4e1d0865b0ed2264461b410788da0d8c31485e10aba12bc1978107126e06940d1829301260d14211413d84ca3482054cbd701521dac09e8ba51bb6264c4cc83cf101e34445558bd5159e327239dcd8d1b16130408e811f1042109c39d476b90221daa0f6cf111dfa391c71e8e5117163c1478d8dfb150207b43d2874a902304f45ea80a917a62e945558bcf130a28044c4480b8f9a345a09ecbd7027a1dae05483ba8d97373c5408bb5167a372c50e44c1989e1ea449544759bf635846f48d0f0b9e38d44b18bd51796396c0618c891af21c544a18ddc87772c94555899517462c441dd413d97aa2f2c0548bcf027a1c445e984d70d962f543178aab171a1dac405881107722eec2fb8d21112a264c23a8acb09811dae5558b25159211944cc89931a420ef41dc8acd19391b2e36588ab06be1f043b585cb07d203cc2d846cb88da117c69b845d07ca1dac4238a4504022334274c0f70819135e23683630c52064c6ae8985081a0f9407b890507cd04f65ea813d17961c4209ecf111c6a35847238e3d1ce637ec6f48d0f0b9e364c09e8efd1e0a3c6c59280a916221fec5558b050c5e139451890031e9e159c1148cb917d2371c5e78bd308da25f47128437179611745ea8a010b2a10040fc82e7183a0acc3658c4909ae3d5c54088cb1e521e944e689a309d1135e5e98f6317aa1744410870b1f1e109c30d82c5057611b422f8493188a3db454184d689d336b46bc44d79fc6135c6f7440197aa264c4cc87fb164a196c56183bd171a12a437a8de10cc2337c52389ab02720ed60a581b0827b2f4c05488b1179e11b41b188fb03f210045e58bcd0d3e18a41b18bd308da261422f8d3707ca2f5433389a9076a368c1df86ed0de6280434f8b2515561fec2548af911da1b2c66e81f3076e1ebc0d8813d12e62ca461989c717062d9c274440197a62f3c4588bcb08da0d8c47d8bcd03f218a44c2845f1a6e0f945ea86671352368c20086ed0de6254a47dc1f90c52141c2558d5f08b922c65e78bd30c520d8c23680a91796357422e8bd50cce34dc50083e5135210341788aab0df22be4427c9991326348237ccbd5171a2c945558b110ff62b7466e884f103e23d45cc81b10b821bbc41e897519be0ef447d8a4b14860fcc37c47698ff23362284c6f519bd13fe34e83bc874f14244c140a997ae2f3c05481198cda2f4a054c3a70152226444b811917962f3c2d0899117961fdc48e8bd3095e1d1c0ac84ff0aba0cbc2f0846d06c62aec417885f0c2202840e88bd503622c942a2411997a62f3c33683a701522f2c2d083a701521fdc5e5891d17a62f3c197846d0bc215741b184af0b5a2aec6628159029e33b4417885f06c61574236832f0c5210e41a78bd50cce06d41e78ae712ea0462336c5e10f0916863fb88971132323448485af0ed2099208ccb9b0c2102a65e985e1179e1e142d08b2517a62f3c19783a70bc22f2c3fd866d132a2e8c3fc83f504c22174653849916862d341328155029e13ec0dc811908da262c57680a1012602a466f466d8cda16843178f8f1e9e35842b38e350452391c65c8e7317d238f42e78dfb1bd2343c6c9897d1c4a10dc4584877964a)))) (q (q (q (ReplayFast.packedGroup 6 0x10e2238c1f9095626a42834115822a2fbc0d744018a0a0bd21d7c36b179e2f7c66d855d0e690bd63858e171c9e210c410411d97ae2f3c08e87fb17a62f545c689e512862c9454b8987158623d43e9411d97a62f2c77e85811e9a35842b38e350452391c65c8c530b9e37ec5e580a900ba1eec6f48d0f1c7a31842728b591af610dc7f18bd3179a0a646bc83cb07e23f4c7c78d1b17aa3d8c23885c5171a1c0c3168a891ce61cdc6c98f05185a20842138bb708022a0c7b68f57150215fc26b89cd1c9236346c5811d19b62f3417a848f0aba0dbc62287ed1b320c944d4845b0f6e33ac1d74115979a04544bc41ed916e1a040f6405d80ba2f5a202c8911a65017602e81b39796158202ec0a9179e10145e98bcb1ac2159c71a82291c8e32e40d987771ce62fa47a78efd1c7a01747248e510cda07b445b8c2d1e0a25f46bd843707962f544fb8b8d0d9e11d462f440583662f2c5ea8744836702a424781b317a610e4143c359179d06ce5e58bd50ff606cc4a188f513de1bdc4f287fb171a2c945618d45155e2a5c1bc8287035906ce0548bcf07962f2c2f9846d1e9a358471a805d1c9206cc0f68e471c7a39445ea8b8d13ca18b473988b70ace08a465c8b611dfa3c146bf8c7718a62d643738da91bd2173c7c783f1200637ec6bc84d70afe232c7ab866e850f25d451a41b384fa38d46b08e471c7a01747248e5117962f545c680a90ace08a465c89e5080a18b47a68e7312fa2fa40d9427d97a606ee3368bce836739cc4f285c50582055c7c783f1179e3bf42f98359188a15b401b8d7b08e210dc20982b3055e0b7c17781b303761ea442685bb17160a1c5f3827d0d951ea67b187031dfa400c7e98c2d10423f8c70b46cb8b92167a209cd3f0bca1b2a202c2c102ae123c2f08439168e0dac1b8884b108e2f6c20284130fc501765ea8bcb0e222f2c054805d0eee1ea45e58bd500ba1d123d4cbd3179e07e41ac850708da12ac1b587fb17462c946818995136e127c39ac0251b4901765e58bd501522f3c1ac873517aa2f2c3888bcb17aa2e346b085671c6a08a47238cb90152400c4f2862d1ce617142e783f118a63bf45ff8bcf06b23e3c1398fd31c7a37ec247805d087237a47a68d0f18c232a46bd84371fc62e2c61687091c2e1e9e7b188208e6b2f4c23684bd0e2118b65d287351372341202ec9e50ada0b040ab835903f22e345f88baf174a223c3c58e2b0b5230bc11f832500ba18b20f6cdfb03d91b3e5e7835917460cbc2f087fb2006340c670849902aa2bb403386ce8ed72e8c3fd8b25132a2a343fc89c119ed1b3e7b18c751eda1daa365c203108e1eac69a44d79c6a3584687896309ae2f2a2d0cba50b420212054c0a917ad1a0671a8d611c8e38f47248e511bf61b2c5e5462d8582316a286cf1117d22e7c6e38c77171613fe457898e89cb32a46c78b6083db37a42e78d9081532f2c0f680a9174a0fbe4dc8734815307b405486ce83db07b4149cb250ff62b0a0f6c1ed179a02a45e583ee83db1394286862f179602a45d782c1164a07b45b6829317aa27943b784151a7e0abc3e0881305e2261c0d8888b09fe134a272c62d03da2aac5928bcb01522db4149865b0ff6139425489f317aa2e343b786f519be261c1bc8a75101518b605481ed0c5a2db46838299172d18b628686810c5a0bc43fd8cdc8c5b18b4206881315de2b0a340c29301522f545e581ed16da2f3c1b182990ede2e34286862d0d0217344c386670fa629d43e687a705e21fec47a47a7881a204c68b468196da0a643b78b8d0dae21bc53a87fb0f9a1f6447a8253128a24cc58c8b170b56337c3d388b50c4d14360f68aab03da196c0548b6d17aa27945c68b5f112a2aac2548b1115b907b60548bcb03da0fbe4f788fa83db1fec054850d07de18bc34088110c2e187c0138e4907e23e3c7e98d611ce60a4c7a68fe317aa171471a8e471c7a39446bc8bcd164a400c2b3822912fa32e45f48e25086e3c446fd85cf15862f3c77e8b9f116238647ab81ed0f5221b478d801d1cc23c12458cdc718ee37347304027979a055c16081f918560b9c4098db510ee2f545c684c90b521e8c3328a2f09f209ac12b84a70fda122401346819ac239cc28682931e9a0fbc4088f8f07e237ec71a85cf1bd2391c71e8d0f1b263bf42b3822919722fa431790031fa625f471284371fc620521f7cbcb0152143434083ef164a250c4f78aaf095222c247dcb25155e12a44a18bd5130e2fea458cb250ff62f943a5c81b07e90fbe3408e731c6a35847238e3d1bf62f2c5e68d79175e392472886cb0d0220442868d6105263d3405485671c6a08a47238cb91ce62fa46e38f11179a2ebc7248f8f20063f4c4be8e25086e2f3c77e8f051e361ea41f746cb8e96392a340c8110a1a400c6b085671c6a08a47238e7312fa32e45f48e2505263d3421b80a91c7a37ec6f485cf1a1e364c6e386810d963f8c45846819e22143477e8e351ac2391c71e85cf1ce637ec6f48d0f1b263c1478d82931e9a159c1148cb917d2371c5e788111f1e400c7e9897d1c4a10dc0548d790d020fbe7ab83ee8d973c4477e8f051e362f3c3fd85cf164a38d454086cb12863c9c7948dcd1b92258c5f28a2507c63924433801f119b0554291874291630fc47c78fd31eae2f542e28e1287df0fbc5ea48118a1a02a437cc9ed1796) (ReplayFast.packedGroup 6 0x35e40dc8bd503a627945e58d610ace38d42728efd1ce61aec1148de912e232e45f48d7b004e3f4c5c686790d8a14bc5b18891095238ec58d8b211376320c78883a7173e38bc40a8f4d0a06283c71944699332290202fc11500c22f3477e8bcf004e0594494805f08b7009c5e6894900c21be202fcf8f17aa0a5c2e28f4d00be3d8c6b085671c6a139473986bb045237a44b88cb917d235ec21b8703179a009c4a4900307e23f8c6bc8bcf1fa6123c7888b9f1c2e20544108dc5074d017e22d805f1315116e0138bcf179a3d8c5ea85c51ac2159c71a84e51ce61aec1148de912e232e45f48d7b086e1c0c7c789290336252480183f11fc635e47e985b11c2e116c41089b30f5630b404c8107074e39245308c4f02d2129c0ea851683a7081c68f411580c235842b38e3509ca3bf473986bb045237a44b88cb917d235ec0138bcd05d635e45e78fd30c5e01745d1819d0336065c8018bd51ec617141f882971e9a10dc3818fe3080220846168107074e39246c687a518ee2e7c0ea8f1116920f4424782f3067a04541348da680bf2f3401382eb179e16c402f81d288b7009c5e682eb08b6074e0e980fc852f2f540cb819b0bc20cbc6e1834508da26cc280808d18d501860138bcd05d62f3c5e985e1065e1b2c242846d0b0205944c5828f00c2315c3d5819b00a6012426b87fb1b6e18442788155045e1d1c0d74061804e2f3c5e98bcd02ca1604242898b051e0fc47f18f8f0d9e400c3658d610ace38d42728efd1ce61aec1148de912e232e45f48d7b1e9e10dc19785e11af23f4c6628469033626cc14b82a5068a36ac1b58061035e205462783a688d32f3c5e985e1198a2f2c0138bcd02ca1604242898b051e185c30f8fe31f1e11b436790030d960cbc7a78efd1ac211a45928bd517a617845e682eb045e105c0b2865f068a014c26b8049035e10b40da8a01171a14dc5ea8b8d02b205945e68bd30bc20bac4cc8745156e2bcc56f82650772094c37a8cdf0ed60d145a58053009219a426b8827035e24843748cd28ed718ac5278a4914e91d164cc8993077a2e346908b290e8914de578850904c911a61f88bcd0ace38d42728e730d7608a46f4897119722fa46bd8437065e17841758d791fa616b427a85650a6e0e9c40a836b08d221cc2534747813e105a117c22f0dd11d164ff85a519e116065e78bcd004e1b3c36589950b021e8c39acb2515e11606242816513162f4c236832f0bc22f342c0819b0ffa0d147168d028b032f4c2f0832f0b0224a2374c221056d1b3e4a48bcc8d972f4c317805d1746066c0cb8dc3090a0662340cbd5152e27f4711448597a60cbc242466f895e1d1a322cbd50dee2a5c20682f105ca117450088c312ea04f43878cd08c5b1bdc5c6898b17a611b419788010ffa0ee46d68cdf12ee25d43c185a5077a066453e804911fd16ee1a88423073e3792283c46d068a118a280cbd508da0d142e588ad073e2b1226bc06508962dda147c92903360a3a234c1651ba9104e1b784078c5210e2200c62f1746398a1d3ce351bd225c471e8501074d0ebe4ff8644874f38d42e78d92844f10046f188e8820f38d46bc82271c7a39445e68d61020e2e2c45b81d9050a313c4c141ed80522b5208ec2c11709041e1138e3d1ac22f2c7288b8b116e22bc1d3405d8c5e24a201bc48f18a9009e5eb805d1796009c3178bd51a8a1fec01b8a97164a1a7c4a18ac311ee231426586f7171a0ee42fb8ab504ca198426e8cfa806f2a5c34f8405128623dc37b8b8d0772230c3308975097e1374689402797aa009c5e68bcf01522f2c1ac848f149a0472013cefd1ac2159c71a84e50452391c65c8bff1ce62fa46bd83af2006017431780a9179e0d645e6848f0a0e1e8c7f185cf1af2187c30b85bb0b8a2f2c3b581071e9a10dc7c787fb164a2ad455b8a4d07e20f2c7e98b8d0c5a0fd424c846902ae0b0401b80271036104c72481ed1e0a30b470c8f57150215fc20385e50b521da434e885711762152234c3af164a1fec0548bcd091e2f3c1ac8a4d0a0e2adc6bc8e7300ba18bc30f86170f4616ec5c6862d07ea126477e8d610ace38d427282291c8e32e45ff8be91af6400c7f185cf0b8a2f2c3b581071e9a10dc7c783f1079638f46fd8fd31bd238e46c98f05185a38647ab8a810afe135c6368e4914c2313c43b85a90cdd101e0ab8bcf06b235e45e68e35198a13e45178cbb0a3a313c374840708d119be6628cba8c5b1fec5928ac3136226d44d684a919c61bd441b885f0f09041e7c78efd1ac2159c71a84e50452391c65c8bff17d235ec1f88d79179a02a45e783cb1c7a37ec7e9832f0cda178462a8de903b60ff47b18c7d1b263c146bf8da90e062a2439b86af067e1ac433f8ffb176e109c4108d81150215fc26b8c6d1c9236345308c4f05ce04542538341020d16ee2e78fe301522f3c77e8d610ace38d427282291c8e32e45ff8be91af60fc480183cb1c7a01746fd8fd317962f4c7a7832f0cda178421b8de918fa364c7828c2d0b023e3c7138f631eae1c2c5408a890afe1cec63645818ff6228c6814507875e2c9402e862f01522f342478bcf06b22934578884e8a0b25045e744e58452314a1d7c62900b904765c6862c820f0cec1aa405d81522f2c02e811d179e0cbc08383af090b11b424241ed9c6a35847238e3d1c9239440f64475891e)) (q (ReplayFast.packedGroup 6 0x337c6d984650b8628ec51b8b69140e28345868379097e24d4344865911da2492049c08717aa17144f28049152e3d8c0138bcf1796379c6528b99173a18bc6a28d610ace38d42728efd1ce61aec5ee900307e23f4c11489ef130e1a045c686f7167e230c7f181ad077a337c2e18a3b146e1f4c42484bf09221a54344863d13b6269c49a8f11077e1bf44948d15052e37a47a68971086e32e43818be9190a1002043cbcb004e2f3c0248087011b379c2d0408780922f3c5e58027011a024c5e982e517aa11b42428d45065e17843408b8d077a021c3d18c5709662ca469089b3199227fc11785a51bd9021e3408bd31a8a0ef45ea86f7171a0b94242816513162a5c236832f0bc23314058801107ca1944661831d010e18ac4bb809b035e230c32b83af039e0ee409f85c3091502c65e985e1198a1a046a283bd17aa1bdc5c6846d090a0cbc4d9805d0162280466f813d0e1e3842058cbd30bc23314236832f16ee332411789ae812702345e78485004e05944c58bd517a611b40248bcb1a8a0cbc2f08681171a0ef404987a318ae12cc5948d2100ba2ddc4ff85a51b6e1ec427840939c6a35845e78bd30cda37a44b88e3d1c9239445ea8b8d011a009c6f390031e9e3bf42b384e5045232e45ff8e7317d235ec21b848502ca262c7b1846d00922f2c19785e107e21e4c7e98cc51fc602c404986811a8a0ef45ea86f717a611b4242832f0bc21c5445189f708ae18b46a18a7d1991024e7c78093039e0174008836b07ca194428388150c5625dc6978b8b115e122a058c6811a8a0ef4242898b17aa2a5c5e9846d01622f5437b8b8d0e2a27dc6a089770f0626cc4948b7d081902c605883e508b902c64c5828f08da26cc32240938ace38d427282291bd225c465c8bff17d235ec21b80670e062a2439b86af067e1ac433f8ffb176e109c4108c2d0a1a0e9c5c58d7707a20a12046c02700bf2f3c36581b280bb05944d9898b199d01465e9846d065e17842428c5915b216b2024c05f00a201243d1805d0cc5017e02e8bcb004e2f3c024805117aa3354402891d111e259c6ef808d13722adc1328dd7122212a434386a3125e36e41a9805e811b0124447805100ba01865ea8d1e80bf2f545c689e51c8a0dec5b48be3092e16ac5438cb7088101760288049179e2f4c2f0832f090a2f5402f87a30eda315c3d5880509e206d40ac805c80bf2f4c5e7846d090a0cbc2f0802702ca262c02f8bcf17960124028876d07dd017e2828c5901260d1420b807500d62a8a02ec82d106101465d28049979a2f3c01382eb009215b4160818700ba2dcc15b8847040e0804101832500a21eac5ea8c2f1c8901465b981570ada061c1608cef17a617841a2846d09e22ddc25340499ac23bf47398d79179a2f3c0138061022a25248018fe308b63e3c23487a3156a01440da8365033601246a3826500be199c2478bd513ca0fc42b38e3509ca1aec1148de912e232e45f48d7b1fa62e343b486f51bc2337c2f28977147e283c6628f4d086e20541d38a61094e32ec0d78c3d0709017e0138bcb00c22f34028805310460e7c175806503362f3c1b28049036a11a455a87a317aa27944c38b8d0ed2337c2f28a39198a32ec4d7849902b21fec59b405180c22f542e289e51ec6116c7c78fe3004e05941f88bcd1292400c02f81151ce63bf45e78051087a112c04684690f46017c2258bcf09fa25dc227831d087a2f342478667156a2adc0308bd513ca116c7c78fe307e2009c4a49003179604546b085671c6a139477e8e730d7608a46f4897119722fa46bd8d791fa62e3459f8de10892181c13285a509521a1c6dc80b1073e28dc51d8a3f063a0c945e585e1141e28245088c35198a391404981af117a12c408d88ed09321964306892481633d3421b88151a160e9a046c84703320bcc7a685e1065e02342dd850280a311a43d1806117aa17144f28f6308b63e3c7f1802702ca0fc45e689492006017c30b861f022a37a47398efd179e014400a82f31e9a1784197834508da02342118a3f06a202c45ea8f8f004e05941f88bcd1292400c6b085671c6a139473986bb045225c465c8be91af60bac5e78fd3040e07e445588470b5239242838cc5020e3d3421b88150b1e21cc02d833d19f902c6719850280a33d8c7c78fe3004e05941f88bcd1292400c6b085671c6a139473986bb045237a44b88cb917d235ec1758d79179e3f4c4c58199023e141c05780b1015a3d3440c8437074e20542c7887307a20cf402881171961047e7c78fe307e235842b38e3509ca1aec1148de912e232e45f48d7b1af22f345e780271fa6262c0cc8507064a3d3421b870315121cdc357833f0d6219fc7fd8bb7084e20846168107074e39246c68d8b14c21e94627811f022e31dc5de8b9f0faa3c442f58cac85e735842b38e3509ca1aec1148de912e232e45f48d7b1af22f3c0138fd3086e1c0c54487370d5e0cfc358867f1ff62edc2138821185a041c1d38e490f4a0bcc63c446980c204545ea89e508d206d428086670a6d1406013846900c204545e68053036a208c1cf85008a6f2f5433c8d21132625d432e8a0b089114065ea89e5171a19e46908cdf132625d426bca0b0cb911a6030811517aa279426b8bd5004e05945e689490332073469080b308d1135e22d8f8f1fc6009c1f88bcd1292400c02f811500c2) (ReplayFast.packedGroup 6 0x18bc0d98ba31ec63e3c7a785cf07e235842b38de912e22a7462989271e2239cc7f186cb1bf6343c4cd85bd17d22d647128437011a400c77e809b173e08ec3d28c77016102365e7832f08da0232028cbd7171a01441dc8086814706cc015862f175e028c5ea802700562f3c08a8389023104565eb8b6f164a18bc5c6887f07121f24568809317a628044fe89ff077211b445688410a561a743d689c518f625cc51380fb11ad028e0d9802b0c5e3452032c3fb09520192046cae50cde15741b18abb19d9009e5ea8bd7011a028c1c4802681472f5c015862f014604545e68bd5011a27945b68b8d1076081c08d8293011a2f545eb802b0c5e27945b680a3171a20ec08a8bcd17962f3c1ac84750ede17cc48386d714ea1fec44a81b10f9a345c683813e822b2f5c0468b6d17aa2e344f2883b112a22445e5811482371fec5888bcf06b22f2c247847505d604742e68c1d19ca32d208ac41502ed028e5eb8ba3005502365eb802b0c5e2f545e78bcb17a62e8c1ac84750e21021e5eb887f197900ae043802b17ae01245ea89e5157d021e015806f87122f52032c6ab12ea00da028c927023500de1fd808c80572f3c5e9822917ae009c5ea802b0f4607b2015cd610ace00ac7238a9d18a637ec2e787fb00a208a45eb802703662f4c5e7846d1e9e39cc5ea8bcb006e251c6bc8efd0d7601940378f8f010e400c051822904f9028e718899b0b7a2fa46bd84370146126408a835f06ca12146d240a39bd2400c2e787fb17ae009c5e5892707e23f4c7a78bd31fc62f3c6b0828b014504566f48f8f0b9e2f3c5e9832f07e22f5c0138fd31e9e3f8c6b08bcb1576312c051c815023e08ea043cbd7004e08d45e7406f97962f5c0138bd5156e2ad43fd8b25179e2f4c197846d13ee26543fc8c6304ca2cc436381b900de340c24c8119010e0d7c1b28da4810f2aec3088c4b010d01be3fd8bcb124e2f3c197846d06c615745708bb3157601bc043c6bd193501965eb8bd517a606cc1148051006e2f2c0138947156e1fec1738bcf065e11b41ac848f149a021c20980a309322bb430883a507460e740328ccc81472c945eb8b01095226c44d68de0810f2ad43fd87f904ca2cc45d8839f0f6e0e945d986110932340a01bc22917aa2f3c5e98bd703da009a015ce7304523bf46b08567022a268454e8c530d762f2c5eb802717aa021c4a38d790f4606cc7a78bd305e600ac0518be91af610dc0d98229010e1e8c5e58bd7004e2f544a382f3022a2f4c3fd8927006e00ac7b18f111f1e3bf45cf81be814735842b389a1153a37a43fd8bcb124e2f3c2de86b714c217846628db10146126414541bf979e379c80187fb17ae009c5e5892717a60cbc1f88fd308da3d3c5ea8fe30bc212140b28cc51316019c3818a890e6e1abc19f86b10cfe3fec5db8427104231dc4c78c4b0516126455d402b84522f3c0d9805105ce2f4c1978bd7004e11b400c85e1090a059402e898b00220f946e18cc30142141c0158239045a08cc2b28489183e324c171411596f60142043c229179e379c5eb802705ea2f52028ce731ac2159c0df8e47153a36bc5f48bd70452009c5a88dfb17aa2e3443f80931e9e2f4c7f18bcf05e63e3c0f687a3156a2adc028835317aa2f5c5c68bd30452009c43f8bcf036635840df8e471ce60bcc0f687a3156a2adc02885e31bf611b424785f30826185c30f90030f460bcc7c78d610ace2a746d78be917ae009c5a88e4907e23f4c7a78bd51fc62f2c4a385cf1af23bf46e08d7b1bd238c421b899b14563c1461680871c4e2a247ab81150eba36fa1a9ce25086e0d4c56887a3164a2f5c43f8b8d0c520d8c4a68af51c521654292881f04110d4e80187a317ae0fc47e98f4f0b9e3bf41c28e3113360d4a1c2cccb17a508265618b2f036101465928bd700a107b65eb8b8d169e089c17a41bf9e9e39cc7248d610ace2f5c11480270b8e08245e78de71dfa1aec0d98bd505ea1e8c5e982f31796249c4a387fb006e07b45688b8d10fe178c0df89a1153a36bc5f48d7b086e37a46bc8ab7156a3e3c8018b2507e23f4c7f188a1198a20545238a2b0dea1adc2548a61189e245c5ca4353945620520dfcbd3065e15b45b98d1916f216cc4c585b9037e015c5c241ed97ae009c5e78bd505ea2adc55a87a3164a014650089ff0952245c028403785d6009c43f8b8d179e0cbc2368359091e163c1b5805b03da00dc70a8a4d07d2178c4d98abd00fa19a456342f5964a2f5c43f8b8d169e32744fe89ff0a5616bc679861902b216ca179cbd7004e2f545e589f71a621b3455a87f9027907b62918359091e38541a0842903da129a114cbd704522aac14bc7fb0b6908d6173862917a611b423881f907ca0acc1198235198508a60d98bcf17a618a42368bd5045e25240548aad04520a3e1f489a919b508be5eb887f19ad08a61918106844f28044fb8984827f2c943fd865b0952139a08fc6b50145046e40387d0822f2f5c6b28d1c8163021c70b8de91ac22f2c41084c1016104567b1873b17a9041e1f2836c81372e7c7a78f05185a026a058cb9f18ee0bd45408f1b1bd63c1204dcf1b044d024e37788e5148d023638681ac810f3d8c385404997ae009e0438bcb0092009c5e7808c810f01240438027179e379c0498bd513ca2a5c5e58d4513de1a045c686f717da2cfc1de85a5035a))) (q (q (ReplayFast.packedGroup 6 0x203440481ac831f063c0cc468385ca0ae233ec8030ffe06b233bc0330c9919ce48c866b900a244225cc20304021dc21c7c4b9071d1936168864c8c970b4431bc08901b5058e0b182dc83bf07740ef81ae8c67025432f463197ae2db455585ee834300d40d086208c5b1c842f44481979e29ec2408bd28bf7038c60280dc8b47049404880de8b3b3d4c7b7459b860e393210bc2171c09125610b8dfe866719dc189c673092a0c4c19986a70b331a842bac691060f1a2c341830705f70bec10bc30d042d142e00e801b0cf9126e333849a810306e4045821101010c0e5c986e282df0c0c0b7449d8c6617ea21fc63309390bf631982fc82db18cc0b642d38c6215d2106c20d05a50b6610682d8861b083421f430b9e463cea005c00b1c410c160058e1e85a735f4169420d8d7e08346aa4215842a382215ac2151c0d002e10a800b1c150aa61548df0842b0c2c2cd830d060a085415a8dba86170aa46fa4301855237ca022cce900890bfe673804485530bfc185821506010116154850b008a19aa1c5cbcf007e037406d838b180213322c8c1b9011202020a1c1c9096a05340a145898372029c0404529841e0b9c31481a3057112ee0e4862c895b148c325431b839a0c94259831a872b2a3454c846285f30bc417c437d85860df217bc2af18420aca07fc0ff020507c60f88b3283ef07dc31b416b8fba05aa16ec1c9028507be0f784ac859f0e2c5e742a38efe2f3214ec781179901060208bce842b0b7410a8d951b2e36346c58205022235dc6be8394842b12ec17b8d4f059e35a46a882a90a16011415182150b120a746738bf919d112ee17b8d63072b359c294439183f2174a1c7c4bb03310e365288a5517c50d9e02181ae85ef16446c140458d6a349a01ecbcf007a01141c742cb86c60d9c3c842a7848630641234119979e0e3408c838e846f2f3c1ca8bf7072108ae239821884470cac29084f68437038c5fb80de84270b2415740b18dee1df202fc05f01620662005c21b0b46084c11182b51b7a08ac0058d4f054e355c11b82051ad5002e11b8205059635bc6c2800b1b3d086e6fc8df70436167415ac2f70b3216446c282b5059635c22cccd9b0b32164615a8d6d0a53353c167c20d1aa50ad610682a71ab1083615a8591041a1ad469442cb859e0a9e1658529054e1ad669180971a491ace5eb83bd0a1a2d4a356cb1b161a2c0a26dc6a509b50d2e5e686eb0efe0d2c46c46a9979a04cc09a877e8d4b11cc5e7468783f607f40cc467d892e00ec06e467584da05441234671923a037a337c497035e00ec07246698bb209c41214559979e15641eb83948cc712cc27a84a682632f343c081310ef919661a0838e8c9f285c5e9464d812a036a214ca5314ae06c21d2c3a508522f8a120c24118060912325c1530a491926291815309f1191e28d8c1b0a2919160d881d9092d1436502850c8c8723bc4758be28c83216463388568c7f31a43c3463b946631bc516410382062f3231ac5d7048918b63e387bc820b2f3417381048c3304145e640ff979a302c07f460d96ae32345ae441d883a2f4a20fc8010771107620e8c3f083d182e5928b008c07218442c45cd8ff62c941fa45bb94962f8a2d9c9ff04c90e0e5ea89f707022e341c188d9028e06c22d0c13903610c5e18b81ac8b032e0c5c48be28acf25d44e2452589ee30fc27c450d940606b2283c88f17ad14160fa860a8a072f5c4438b7116a91406161808901bd1396438887506f110665b88b75083113065eb8b5b193e2d5a251c0950586037a250ca7714e62f8a24bc109021606ba238c9e313ce06b2234c47f0116036a11bc00b1b3908c65e286e082d72f1c0b542198082036a105c79b0f3a2f8a102cd8d1b16303c6b1400b9a9e081411882371b0e082c69d8d4b1ab6081411b82191b0e082c6c48d6f1ae2358c6ab8d49001634e2102c205046e08c410c8d731aea358c6a78d5b1a9634f4005cd2b1a46301c692400980162efc004445b80162ee40044449965a002a220cb2b001510f6554800a88532a9c0054401954a002a001c95f00050efe4ae8002875f256400143a792ae000a1d2c9510015001e3f8800687471fbc003439d8fd6001a1c2c7e9000d0d4e3f28006869b1ee4001434b8e0e001a1a4c705000d0d1e37f800686331bec00343178d86000a18ac6c100050c46359800685eb1ab400342f38d52001a171c6a5000d09f633e8002847719d400142398ce2000a11ac0090c9e002a119c0090c9a002a116c0090c96002a114c0090c92002a0dfc0090c8e002a0d9c64300110606320800882fb18fc00441798c7600220b9c635001105063018008826f128c004411f89420022002c34d0009046e1a5800482330d240024115868e0012000c319000102c618b800081530c5400040a38622000204dc181000902360be800480d305e4002406382e6001202fc1410001014609b8000809301a4002402b80c60012013cbd7004e2e945eb802b009201445e98b6d17aa009c4f2878a80a300ac0248bd7004e1dcc0158049004e2f545eb8bcf044e3302015cbd5004e2f2c5eb8ba51236374c38d89b9022d009e0d9802700a22f5c5ea808d009200ac5b689e512c2225409f402b80a2009c0548bd70056017a046c949015101460378bcb17aa028c5eb802b194a35940288fd3004e01946bc8bcf17a6) (ReplayFast.packedGroup 6 0x32e5e6848f00aa188406582888e9b3a2416b8e86842b1d3458a82151c350b061608193072118e62f28b6d0c711e7e3cc879f036113160fd84c50f7923ce04a82d111df08fc475cc29047923a637b89f891cf0bc449d840c91c325d434d81ac91af1bdc4b248cb88ce11dc2358be0918b25dc19e89c485e7065417948bd8e421c940d6465797aa181c64b8656917718a40ce82b8916f0b2421d48b585e20b9c3658854887710ec15848b185e20b9446c466b974a24ec389866a910f1c4c48848839f063e142e28f650ecd16ee52185ba91032a4443ec66708bd21de16182ae90eb091460482468db727b436d48739cba0a0472f486f933a267c1de47b7933e2bfa3aec7210e4a099215ac2b51c351d3610a8e1c881f103c7bf8f96881f103c4df41c18082070225cc2c3097208fa32ec0bd156a12a4198865c8da30b0c42382b28d071c4c3db46338c520b0c0ce86828bfb2f4c2f0863283ff2c8c0ff447d85a21d721b4c8830da218b20d0c36903410a7e23784a2841b11f41064231812e08c2148c3010e9901c603a806b17aa01c433385fd053e17f403882908bfb01c447e45039112221c261c99f133a06b2219c4c3098a0662208c8850bdd05be0b785fc88132db45eb42bb97ae2adc281429b8d3e214202cc0590c4103e616282bb17c101c6038899507fa10cc2048071053501e65eb8c95133e01de13285f680e31024208843300e201dc035807507fa03e403c8bd500ee01c42088bd715a6090a436c2f105d62c9429588598d3a1eb23c9c0410c45044e4f28bd681f31e4c5eb8bd513c22e3432a8609022603e42518ac081f32f5c5c68ba30992099438e84a281e303e4078885a84870b0c1214793957229e43c98bce909f2f340808bfd0c31212e047821a908724ec488484195261a7c4e4483f979a2a4c2f347c38a460584454412990fa1bd43e141238fda048c09484a69063027c0d742498bc20254124482d807228a20ffc94b03fd0c8e1918357121520660d2800d06d200d440c4823806a188a334c1f90cd1206631081988cb32f3c2ae8658807b046401e81ae902b1cb439581ac8843223c5c68b5e88372f4c2108c050835204649d88d2809f013c07f4659979e0d6c32c480d809e040a405c03b0dfd2006168823e8c1f00ec30747ff807606ba18bc10d061d000e13e8003062d15e623783eb0fc501b606d806d01b9118631484608aaf155c2bc4419865e1062034c23f00d2090a3f8c69f05391fbe086810f17c105760ae82dc8d2324fc34847eb8a420cac278407380e601b411e430d840a0c343988d768fd30d143604495979e0b3c6238392808b25ec6fd80451ac612544c0430192f60c022ccc97b008a166473e42b592f60ad2154c97b0551085e022897b042d08564bd8214862725ec41f80450625166e4bd80450b3515d64bd80450ae90cce022897b107e0ccc7a147e5808a25ec24a47d5808a25ec2cc8e7685f725ec02282fa861b25ec022830c840b25ec0228204860f25ec02283071ca51b4e00586d28fa31c5c38d81ac8f7b059c16e47b985ce0df23dbc91b0f491ec60d784a7065a13d23d4c8130b5d1e9649f880f122103860708bf501bd1e764f889f30359046e08d81ae8f2f11cc3cac03501b51e3e5e780350f1d1e4e161821a8f232f3c1e4803b07250bde3178ba505ed1e1e5e980950bc2105a3c2c2c305ed10765e9846f08391e0617382b28eff01144bd82fb13011df61e283c717c11dde4cb897e8edf025404b864e8dff037460180e08d1b1bfc5ea46858d1a1a14296476b811e09bc123475d82ae1d72326c03f08fe19322eac5e10ba91d7601f856d03890c1620686c4801725ec182876b1bf607843ae800a8ed70ad4005475d855208523a3c7230de217a236bc2eb0dad1d160c882f28b270b2401980da8097012c01886208b0b164c2c28b008cef19dc423473b835a14ac39386990a591cc66c681111b151ba6391872703590bce02a82f28dc32f5c4fb896085e700cc310423985e603e4151412f88f604bc06f40e9847203a42f346978f2e1e545f144618592064c1584081814e020217ac2e505e90bfe16182fe887b0d941af821085ff1a943f1846108ba2f5c37082f7055e0acc2a987fb164a0fd417f82e70879175604a86e8887b2c945e6869f0cce1eb435489c917aa1bb430482a317062e2421e87950d7d0bfe592866717aa0bfc5c6883d0d2d08362b4820c85b31fb42ea8504841b176c0fb4205841a081416c42ff89a61a7c5e682e7171a2202022c2ff00820112383cf051e3500a606f802901b51a5e3d6881f0d2e06c231dc63b17a91c1634f8bd5152e1eb437fca3d0dda182237dc8f303611be604784a68dd7023c13d82a68dd3055c11f44299ef210a47bd46e382ae13e2370cbcf08e611744554211841e08440cc46d78592061c15846cf859a0afc5f04147971a1bdc2d3814711b11b0e47086c28d971a7c5e646c79b1a362c095c125025606ba361c8e717c50bd60ce82ac85c70bd417182a28d8311bc22e46bf961a2c4c5f140f581ea0c44151430386061cc235dce3d1ca11ade3ef8c910d2e2c944e546b591ca1bbc46c46a788de1182350c7d911c6236a33ec6f30bd115e62bc85548bff0afc16d82b28893246433e891088832c842ff440188022f8c220844916011a4648c87b28b0f161c2c189c48d17)) (q (ReplayFast.packedGroup 6 0x7e43c044419ac62f346bc873108810cd618683011c062b6c3a4844d120238d42ba833517d61d7a569c9a90721207643986c68ecb2f54429881c8c27108455442d58ab6184c16a87649003055c4004acf82aa08f24f0c5e5084123964f088e48a6714cc29a87ee9247248c279428182aa0a0411e4acd8cc21f9a565c93b111e221a563c2d10ef92b0621b8702878f0f1c11b427b87860f2413d496592ca0ec213dc27f04f52aa62528aa9035d221e48e8886957706d41324ab995ae2f5a123c089048d2ace041823c955b09fc11e428392ee145a13fc28304fe06ba0f7c10f03dd038e04780e29553023c57d46858d0a06b2553c2d7123a036a552c291143b173c56d49d5927602c2482cbcd02122412210c26d02aa09020f2caab0841078e0f181e5035d25e65e6810912f10c2e78886fd06163c9c7948b3d1e3e27544ad8a1d1547399c19b4a9d84f2060a54cc90d121e2bf2379cbcd12761bca547c6f711b12a1e42388ba950b358c4be49d18882166c2e387608d872744361446b88d61fb2435c86b1f0d2a0e17887c094371bdc304483f901e2e943d0891b13722c7a365c6cb107d248650e81cf05091d962ee87648d1716ac64c44cb979a1a7c54b868b0f9e132c45e48098d3e04c2345c93f10121a2c45e892092bf2f3449f8a9312bd22de0c988b692af286c78f46a18fb2238c35048dd858235da435cc771ee11a8646e8c710d4121a6434886b17c51bce5e686f7152e03a4379486d840a1d223bec03f08e6036a293c87912ad110671a85750ec22fac29343db971e11021eac90707b60f5213dc27b04f21df240cc69310a91b7605b80b310d9032e1b880ca8cd72474335400f8022003c40c45bf8dba16fa13ac2750b7d1b7e36e86de94fb09d436f42b5856a304210ac21518210cde7408336879f2e941e7473b89861cea338c2d70ce10e5e1cb8bce94a702cc5e042c18c520b024a0c729128122d617288b48cbb02ec32e48fb895e062c2af894e8c6707e43194811893223ea3eacbcd0fde0402027cbcd0216013a2c4c0890b111b1e6c68d8b14a61b1a0c4c6f7102106160c481850331149e3ea85268a7314e47f947e39cce1d7a1eac3d5094916667b18f6c866b166419a43ab88de0d143f143a987520eac07e4a7b8d260a8a52acbd704ca2952535ca93122528be6c68d8b145e1b1a530c39f092e040252bcb0b035929565eb8ba50821294e0ec879e94a33c9c4ec8f28824f049c091474586e21d12525c4991779292673f833694872f3c01f8a0a831b06340a149d78786275a51ec1e90ef928ce5188a0a945f075c3cf43d587aa241a516c749089928ae1e183548a7314e47fa4a299e62304c7ab4305856e081c1824a179eda2a0a50ace7b066928462268e3f1ca119962ee8be08a7707e42eb82710cc914e629c853b035d1be637f80390df203823efc9df0fbd068642f87cd1055014e02981a08de722f40d6852d8d3614b2017c035005d0e46161839086d31bcc1b44047979a011c34f8a9712411d9623b81f68ec71d8c3b24a0b979e11cc311441197ae2dc4208496f88e6117a4a9cc7b10a91c3e5e6869f18e62a5c4b7870f12a525be37682a2924f2e9449348b392de22ca3d2cf270f6a3ca21e7c3cf0f4919ae447866a92972f5454b894a94132a1c1f946bf9266251435f49d39bf61f9461c497f93c2205a15cc2db057117b64f085ec91cb2a44538404789521a7c54b813112a500c601880468d87239447186c313a606c2022cd4f178601123bfcbc31a9e1dfa3b2cbc90ec916666a78bc30b31085e6a782168b37353c5e1859a8aeb353c5e185748fcb353c3f247d59a9e2f0c3ea42fb9a9e0bea102cd4f04090c1e5e18d4f060d1b4e5e186d280172f0c0058bd08c7f17942f745ed932a25fa16ec63f0bd9011e023862082b7056c16e497f94f22ea438f897e86672ea438f891086272f0c5e48d4f06261d945ec833293e31e8c4a749e383b229d24a8c95113b72db44e6c09517a5272e5eb89ed0c61272634f81310f591d7e3af8334937f126457f49b598860b3a3f8cbcd15261fc2418c075008620c24d8c34115a90236046824692bf04c44af49a7979e15b416749a182ae2d024cbc68b127e24424c1c47308b916c623985b09047129415345b18b6211743f1866714620fb21cbc47f1045065623f8396831f06540c747618ec2149a32ccbcf035e00ec32c439780760e5a17ac62905e92606247846292fb353c5e68d790e620bea4bdc79d17a50c366a7830c8dc7157c371427b868209ec3be4653812e0254329495d960a32545814487890e11ac22f44fb835e088e1958223183213ea3a6c04312b9059e19a8b808287059c0a143358e9a0cd2293c74d0a4d0cde3a683368dbb1d3436e42758e9a09d2189c74d06250cce3a6833289e317840ab84f118ae13ca0a6c199029a25c63d584a70a49257e54987ac92bb00e42fd495997ae2e9c4fb85f692af1c4c48d891092ab17147b249518bca2dbc11f4859932e216218ccbd5147a0c64304494b8d1a1f4a48fc915123e2f8a4a0cba7124f22143484925811e0392122c26d0489248e04184fa92431bcc2f3490b90be20aa25dcab30975241e138826b17c107060ac892310c20702482c0a5109d1ade17882b289ab135435b48ff858623f6084884a91f72c9c29e8b048db72f5c5558ba30db5) (ReplayFast.packedGroup 6 0x39544494b0f979a35e4398821694ab39cc53e8b0b0f711f1613287c48f3b1fdc5eb8a5504ca0dfc3ce4b0b9c92002c36c86d50b8e38d47204b09895e2562581c249035d0d5e2f283568efb0b243be4549964e15241fa4aff873e24b466f421b84362f3a57dc47306c6117a2b3c2890cce159a563cbcf065e0e5a120c09b0481001600284f28b2f17d42cb4aa18042006416184a5011e2a3e0fc82a694ff2f341738904904f010401f882684930554252824894d702545a040498092010c07f47e194022f5a082cbcd092e04123e2c1ad0f8a1f8244bcbd308fe29fa058cbcd152202c23cac089158d1b96372882a8ceb025423f82c30f2908461688674828708440a18198910f225c49f8886946b18a443b4a05865e15742578923070e0d040ca424784f6091a3a7c74f0e82344c5ea4591908e16424f3cb8d151d277e0c5855f13e1276e1758a868be711cc2f949d3956a16ba4dfc8990c59249608489248ac72f3c01f856308e60d8c08c499f932a29aa0b8c99502e1262665c8a4892f7224c72a85b3872239221d1c5e515fe16cc41d435387460d4c42b46c9940a1b224afc9d30ea901166bc8bcd0e6201124acc33b0a421fca3a4c30d0e910626496818882e329ac59281711081253e102830d1af21c546b143cd933e0f321b0c3610ca1125601d8494921b17842104149896a05223d9c9390f65240e0d889df1765071606e81190389044608880de91f70b6c1748be088d711dc23547d583f20b0c15942e185c21f5246dc0b7179a250c39d8a9113cd23662dd81b08c1f2a3440b40b1979a250c058429b964a0a6a300c60f0949102e447860084cf2c4420541898fba099c0c441e5974a079243dc93b0dee214a191c345064515063d18541137d1cae1e1872a848b0554122415d8d3e257a0a4c14902b9210e2ae894e8cfb27fc33e47bd956e09941dc867c8ef72f3c23f803f0ee91b2e447818882b705240ad43d9829e1ef2188c3d9179d0a765e6893f0e521b2a098c131053a0c440d8472d82c21462395c32907251b9663f88248aef15dc28e87f28c1b2f3454b860c868f236c1a388d28c73211c43b45d3836a211a2c9c34508da2a8229ac8630d1e215a282c9e50af22f4a02cc03500b10ffe5e6869f152e250c37b82a286cf025c04a897b0bd10b36447884283ef124c3f741c580da0d9c56a4175859a07da033c5d1039e019a08dc2f112720ac2070c50501c21c9438d8bcd08de05d45ea8bd7171a038438d872d17ae2f54484890f1556046a0bac55f095e12b443d8534823711bc5eb8c9d1652132408d8afa81c32f5c5ea890f07fe038466081c481c303845ea83ff17ae243c0ba81c5940226145e7417597ae26e44c440e18cee1eec59284af0abe12b45ea8bd701c214144848903121a11bc0ba8535065a14845de4175971a2f34265869f152e1bdc0e6897513fa215451a88d9038a08e40ba87e687ff2f545eb8b8d12121cac132895881c30384394859281c323ec2af84af0ef60b245eb8bd50a0a242448786390ef62f5c2e98aab07ca0fa423785050dca0384091c75d17ad03865e680e107fe048a2e9c2c90c522f5c0c98afb06ea0ddc10885d30eba2f3231ccc9d0bca2dbc31c80910efa2f3a47dc2c9012a26823bdc7130b270b045e643ff865a0ffc29a40e18b260384084814c8a0b157c28246778c5223ec32fc363179d18e6256877a897309945eb41dd86c6260a08dc2c90bca2dbc4ed86390972037c014811b0cbd071633b85d482a707740a981c495ff17943004213948a084a572c2070bed27a61618847056d279e37b80e893ab113461187b88ef706bc2538afe8ed71f740b488d28dcb157c2564535892e2b940d74505979e0d8c576427184e21412286c50d17ad141629a85048bab0b442ea46c98d921b942f4413983f20b0c3b54133827204cc46a42b5856a383410a82a91bd2309470741a78ffa069a2fccbd517ae2e342fc43f797a62f544f483f68ae712642b9405980220162341c8850d0518364ea8bcc8a4f24ec29343578c1a2f5a18dc3570635168650285a08b130bc43bd41fd83fa1622179c37305e50da64f383688de71bcc0d648b78082036a441c5e50cbd03c607881b0886b220c21a47cd8f9a094a146ca7505191a0e5d2868282a318a445b411b82a2046a57fc32d182926860ab85e111d6268257dc6290d811e4e48e8793104d29fe5e9832f0bf9107653f866e824f03b407241238122129c5de41218246049c09084a680eb2f4c237829f058602542f08029083a2d1403a8b94823701d408d431f863e2c3a156c2e704220ab2543c2c3150d28b619384f48f1325dc28945e788de2602088c5e702221e224e3c797033113f65eb8ba713ee32fa18dc33d063505fe3d184fc82eb05d40bf89c682c707e40cb814f02c527ee6fd8de90b9e28b23a3c61905122f541cf8667171a27dc303439d87460e7412945a1912a1d1a2b3c9fb0c310f7e546856687af19842d043d584da09bc1ea83d707be06ba579c53107d92b9e35189c495cb02440704aa985a212945548151048101664d980588d9f1b3c2fd4ae1894e1d0a556c5d715592b765888afe95b302244004ad7979a35e439887e4943712bc25386e28bdf2f5c2868ba30bdd24065ea8a9114351dee1cf877b01f91f0610187848ebf081c3c2457585ce08443e0444d8586))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241405240bf818a02fa124c01b04910d9e31783a2817302e41b346c991322f3a341c0b3016a236a191c0110645120e30a848286e71c6c401404b86e6012a208c30d0d910f6644483d883f712d40fd4059801a0162186c29106190da65528bd7174a22145ea89190d06279420883690eba2ad44cb4683979e2a945eb86830ceb2f4c33a8a86814b25e4052866715cd02061f48080954b2f541c48bcf179a149c543c1651665296e4bb8514842f085c56d48cf91a2233c66f45db886e1c22245c48b0f0d07d653381f50f49156e4f68a5a8907156c2ed848302e9200e4018a1e94fb358c56b494f929e1d82305c80f0c15282e1af803f0ada0c94505422594621dea10fcbd7110a29f210cc225043e086218ec31d035d01b60368340934f2f3c01f847f065e1dec62189a69177318445d4a8198ba3d5a428ce0310a129f65d28cd694ab2f3c1ac83c98792226250ecefb185916262c48656942b3d3c63b49a5950231923abc99b18c107c64d281f0814b2f3405281090c31036659385830ead035606a80d9054d28162538d98917709cc0b347b38b062c2214ac5e1012a24340aa826d05291d5e4078afc8e433c1439042698d461eca131c26304d203f210dc0970eae086a2fec5fd17a515fe783857e863322ec5ea40bf97aa02fc18c817a8e571cac5e74729979a2a44394893b11ad27ee04d8ab293af0adc61182b293a72f3c0d78341113311cc44c4989865e0d941cb495b8b9e21b44b1494f8b9e258a4a0cbcd091e013a498c059033120e65e783c31631012e0d2804a852b0a5411e46658bae1992148c29115b6303441c8748922b2f5437b879c91e7192465d48dd8076012416748bb951a170244cc03b15a9224e01d8612911b3184443c1670e2e363a2fec46f0bf921e615483fb1bd235dc1688b8490a32b6c0f082049087258c0f086768f8b178447947b380b621421c6c38d14e91e765ea8a970cad1e363a489628d871b0c3f34627946e16ac32188710c4d18d65f089070c691dfe1958a2a8eab13e461e84f482bb2f34394815c840b081456d8c0d107221b23a8c3fb18991d3e2e7899a808b1b4c022421787f6085a390c95b1e410cde73483368e2f39a450a42b5856a3902389c2b51c85002e15a800a842b085472046f1842a390a36fc21500151b263bf87508cef1dfc3aa430d8efe38fa148c30d05210c061868300840b0814148464d96621f12316c35b14090d9e0598366828729140a14323802e0c8a2a4c4af108514a63fb8931122a24421ecc7230d9107ee0fd83d88a0b275c5e742679556099a138c5d704e10d764fb850480b30d7402c44499462152216ec2dd17990dfe378888d0c590c1e3d18ae482bb05745e642cd979a35e4398830685832e943ae82cc830f3bf401e4163964a2102022c6d5008904a63ae8926808b262413a403d807a085418082051aee0ad46fd82a91bd2061c5eb8045010b18bc5d28928808b0ad410a8301061a358c6fd82a9040a35e46bb8de917ae1d3c17582c9008a0ad46fd8215060208146bb82a91bd2149c239803f1156211c2b683250c45011645d8b850fee1c4c44380851a8a0f3c44c89d2807b002c01e8e350f3a29f436f8e731232058c71a879d14fa39cc36f80450c6604a20b1ce491126058c4028bd7174a0b041808aa5143a37a458f837f1ac6193201ece410daa29f436f8e73197200f47398caa807b2f5c224866b111e24742398bcd1af208141808aa5189a37a43fb87b3007e0b240c3871b0e2e09943b682cb124a11f40a9803c8a4f00d40cd8d468893358c1868301154a31346f48473007e0b24036864b030e0b2401f84730ada059423e8153131600f21fdc20506010b06102830d1af2149c6b1416385820fec43c82c300a60bac5eb852917ae0bac0298879174e058c102830d129e35e46b18a871276073422486cd17a914a631488bb17aa07741128201171a28042dc883a87f735dc1028162858331343fb8301040a0c346bc8d630a4e32aa0b1caa50cee37a2094c62917ae237472185bd1c7e04a431487f7127223d416182c10a520e444fd81a5040a0c346bc8d6312821a7c3898afb069e07745ea866717a628045c68d0d0f1a205a094cbcd12822bec0ee8bd50cce28044618b2512ea132a022c79d14fa39cc0b1879d14fa39cc36f8bd7100a38d448c8ba502520fec5928b1f06fe390c2de8e3f008a2abc3ae87210b5d058e5e68bd71c6a201443c8919174a0b343ae8a5517a904a65d288051c6a21e448c82c3157a2f545d28e3510f20e2452a8bd3112e1e8c4dc8a0102c604a455d8344957b2f5447e8e350712335c5e9847f012a17841978a550a1608643d184a71579295671a8b8d07122ca444b479d9c6a2c545858a5517ae23745d2887912321ecc1bf8d63061a358c2e78adb06022a946f4864d8c9a2c3c3ce8bd294ab2cac5968a550ff62f5c1fd819b032e01bc599cbd3068a225a596c1f9058635dc1028301154a31346f482e5030e0ada1fdcc4d164a0aa41808de9040a0c346bc8d63155e250c5f2881b07ea12a41fd8bd4965707e44ea8d77040a0c0417a8c4c86ff2e9448c88790f6620144dc871706fe16ba46ec633189a2cac1808de911ba0812595caa5040a0c346bc86831ac52c8e084809101c92c661958236962f19ac6b14b158016390c36a479d8e4a1c843ce48939c86) (ReplayFast.packedGroup 6 0x33e407886e889832f5c30284c114b72804360431993ee0c62501c0811549047e08f8be08fff280c5ea8b8d12ea0c6234bc7ff15a91a1634b868489471e7c251499b958230b44adca891042109c38dcfe307e21c6a404cc77101123464d2874311ae266a281cba30a05161e52d8586876f250c46883b6906f1bdc5c6883689ab37a44ad40fb964a135463d80fa8d6f1fec51282c30d6d25fe546897e84270b2401f846904252066431881895b728c441c4ad7893220e237dc943144a1bea2cdcbcd1af21cc42cd4acd91ea205a345cb0d0d15242e3e5890a957b21b444349538e0e2022124c2c303f2128c124849690131d0c51488088bbf1f0c2ef48098a9a266a347cbcd15262022058cbcd01621014374453590c614d434789528fcf039c06280c112861f9a55dcb8d19f124ce4a188f48c0724cc30149978e12358c4cb49ff8ea237ec6f485cf10da2842043cbd7171a021a444cbd7111227fc3024aa58f0626a20c7c38f031e056a4a7c285129d2a6e51482850ec1002e15a800a95071c4c005485190a21c4a4dac155003e006c2538234910f1d5c443489b952a34dc44d42859b9a372414248d7904215342e288d68eeb0cbc2b689b50ee92a06410899a9483392435d48039512200a50cca950ae9266e54484270e351c262bf8a808e031c244aa87008e372edc50c871a91e73c4445d471b8d5e19fc47946df8dbe1c6c35786b912bf257c358480390421cdc21386af176e19fc401495f87e219fa1efc3df14811f3658887cc91bf3bf454048d79e9e28a23e6ca750f9a06c23f3c7e703621f6446f47439ec61c0220fc75713090fae71a841f058908d600d801f0e8506fe11a822d037d0da62c582e906d1078618081e107d521463a883fb10a119fe7fd867e8d5f400c357470b99421c2a380c7010e1510de21b870a8e07328438147098e021c222dec99b0b79220e62e8c648e9f2dc4441441f8e9e107a09ec13d17ad1da61948daa8cb31da45eb40bf817e2f4a124c02304910d6e1ad8658908724e4541477991ae2f32186c84312bd0b361668bcd1af21cc4186420f8ef22f3a0c6c20f031907fe54d81fe9417282c5e74a958022370a3a7c2170e9d295e2df8e24943f29240228e24826b04d421349f58e3a287a48dc995154a2a544fa47d1923626e46e943db97420f6a238c4710fa2295a489cb250d3e2a5c4b98cc71462244a215c32908550fa65eb8a0107d20d1456887ab0bca2de2559cbd716e221fc722477986ca1de2552ca79151a26546318a70952b2a3420c486597ae2e3443f88f0871b2184432838c842f085c1f546898d1218f21edca9507b52a1e5d28dd294b32f5c5d18cd691e32f5c47885f694572f5c5d18aab0bed04d6495882081e304d43ed80f091e3328c2f8427f9b9a09fa446cbd704ca34c237dc81906f115362cc8dfc87c323c437d43dd911a2f5207cc3dd07c2153407c82448a9b0f846e6854c940b15b4111487587ca3692272c4e50b5511b61a2846d08cd09fe6e4827f14cd0946128825b10e922364fb8b8d12011d0e01188670e850bee2ae8a04858b38d46f482911c7a0bec446420d858a08324e4c1671b8d223671a85cf1119144e1a28c3486b72f3c2ae835b06560f0c30845118a26315c28849978f1a1d824c4c2f112720aca3c6cdfb0f1913fe7888a49173e371c63b816709fd26165518d8f066d251e56181b08f1b37a42e7878c9177373c7ab45979556165a45cc629034a1032458c1a303f516e640f81b0883f107c2e788ba8b2f2c443fd8b048adf27245e643738d3a0dca2a6c1f907ba372407c8b06891b1bd4523441f9c9239440b3856f11190fae1808c4c811701bc0458bd30ef601bc5e78365150d0da6246861f0b2d022e5e7806f07d622c42a68bd306d22f5423f8bd710fe1e8c64e808b171a16e43d58b4f08ca06d420f48b197a60da41f58bd508fe2f5c43f87a31a62022c5c687ab16520d94360436980de2f3c1b4489d9402225a44dc9b3125116e625a8499179e26242dc87aa913326245e7482595562b7233ad0031171156e43687491af2156c6b144198e3a29620ffcb8903fd10465e68d790e6210421f5cbd507122f3c1f58bd70cea2a1c4a385271799022e5eb887f07122e3464e8b2917a6022c20c43eb97aa0e245e78bd517ae2e3471b8bd517ae2e3443f8bd3065e11bc4c2836997a60da41f5889686d32f545158a970dee2f5c5c6887f15a20da417882eb11622264412889d11360b8c11c8aa486d30da43178997081926165a78b2913fe27f44c285a5059633c2552cc81105d28ae1b4862f132e24a45e6482597aa2f3437b8bd710fe2e3445882f115a2226444e889b1049265e5ea8389132d140e5558cd70a062b724cbc19703362ccc5e7493d867a145a479c6b1067d1c363868d628ecf13bc3b348d79522235a46dc6ff10961ffa342c20b036107860f082908cff400c33f44c389861694342482584720b8c4124899959a22c2342c6e90d091d9e2758236885728ac212c42508562f82207c767081d0f6e49e83da812315b4479406b909e024403541e183c23422035c06b082d085e10281e1042d16e604585b890071ac435c471b87e2286236fcfd71c011b663888d62881f3e0c20746d58dbe1b62369c6d30db10e8e36f86d48017002c36a42d98da61b5204bc0970bd106fe0df82d8814b)) (q (ReplayFast.packedGroup 6 0xd8c4f54047901e2f3449f8a9717ae022c592806d17ae2e944428b7113ca327415d875d008d01b65e982250ade03843ae8a9880cb2b04401405197ae2f3c028810700ca0d640368499107207245ea406580ca0144457808b0e6639cc0838e490ff624cc6bc89ff02ce37ec6f482a9189a1c4c4e78a4917aa0e240ca8f111dfa0144457808b0e6639cc0838e490ff624cc6bc89ff02ce1c1c6fd8de90552313438989cf14922e7c5e7803d06161d0c0608fd3165e2c941a9869d0d4623d41788bcd10fe11cc47181d7018a2e34523839f0dea1864446864d02123e3c4ba89931ec62e4454483b711ae0e420e4c87f11c6075c3508605171a0bc45e68a47091e29820cacf4f1b8d0306028808b0e662c9423980e7018a03043fd8b110f9a1adc10c890a820f014404587fb10be2c9445a87330fa901b65e7835908e61f2c42f81d70ff6242c145825300820b5c0368ad481970664051862280a30144032cbd517a60e22028c46f17aa019404587fb179e0d64028843908ea15e45eb83890cce2f345688b8d065e250c37b81ff16d62d9430480cb0d2620641518b1d0415032e5ea848a80cf0de43cd85aa80a32f3c77e803d00ca0d6423781070b8e3d8c5ea808b1bf637a41548c4d0e261fec2e78bd7071234c4281887f171a0d741978ba31e9e1e8c55a8ab71fa61e4412485e31ce601445eb8bd500ca0d7443f89611a622ad45d18ab704922e344a186f715762a443748965089a024c52381b1113e19f42614051979a35e4398886d0b7a29246bd8067179a123c5e7832306b211bc53f80cb094e1d5402885930f1e01541a082630f85019e7248a1102ce30b421b806717ae34c455a8ba310fe2adc1248e7307123d3c2e78de90e1227446b186cd0ff22232033c54d1eda15c438d8c8f03b6019a083c06517aa2f3c2398bd7071221fc1ae8bd312c20cbc08385e516de18b45bb828e814b2f842f580a5032906fe5e78565078d065652a84a7179e0d643e188a90bbe274c287857b0855052615f82b8814b2f8413b842f037d01965eb80a501162c947888dfb1bd20aa462687130ff62f547b185c7158621fc1c48b8d0ba23d3c0ca8227179e3bf47e9818700ca2f346bc897b0b662a8c1858b9f15820744518831901162f5c0ca8bcf030e01945e68efd1e2237ec6f482a9189a1c4c052897b0b8e35e42d98aa3173e3d8c5ea87fb164a2b0c2e883891e9e0c2c56081d106be0d94518822707e23f4c5e98fe30b9e0b9c040843d055a0ac44c58149174a1e8441f8a870392263c55a8d63102a31dc1ee8f8f12a50c660498849036231dc4b98821063215c47c78391884e07020e8c08b17aa089c7e98bd707123d3c5e987fb164a2b0c2e88b8d10fe3d8c2ca840115a217940e889951332264c7c7864d151237840e089a3084e3ca443541d188de2f5459283f5103e12640d8889903a2024c49b80810f55065632f8bd507122f4c5eb8b8d10fe022c3fd8b25158616542008451032a02942928bd501162c94557839113322be457a8d1c8723022c3fd869f12862c945eb8bd507122f4c2ca87ad07220fb2292c391179911464cc899315f22bd4690440193ee296a1f6cbd50dee1a7c4a18595171a03c435486c11402337a1ddc667151a2bea158c2d712320ac20e0cfe31fa60fc40e043b7979e0d8c2ca8af317650d3e34f83b712950b360b387e31ce6166c41f8d62849324e440a867283832edc33a40a597ae022c0528bcf030e11cc77e8fe3164a3c446fd8de90552313438987fb0b9e2f547b185c7158621fc1c48b8d0ba22f4c7a782271fa60fc40328bcd1af221b42de824917aa0e245e98bd7171a21fc04587fb164a2b0c4ca8ba313ee1ffc5468d3107ea207c6538db9156e06c40e0809284933e3c1a78ba503da1f446b182cd06162a8c5608b9f15121c6c213882118ee3734424824901250d3e7888e73149238945cf8ac115121cdc35786b90d6219fc5db8427104231dc424844d012501965ea82271fa60e247a787fb164a2b0c2e88bd7171a21fc7b18dfb1bd20aa462687130b9e2abc4a18681069e01945f28f8f1ac61d242de83bb1ce62e9445e869087770fc477e8bcf1fc63c445248e25173e2b0454487370d5e1ae4358867f176e109c4108c771092263c4da8092844f2f5c5c68aab16de222409f41c189320eec5e7832f03820d7c22883d883830eec24c8899179e0cbc5898bd5151a27dc4ca8473164a1fec24f8aed046e01042a287df036207442538525038201441a28227179a02040cc865112ee17041f689d90b010f6644c8bcf08e62f34173808112f2066402888dd12e10d3e5d18b250ff626545808b1304c22adc55a8db917aa2a344fb81710d3e21040ff86e9036207cc2dd8a710dda18245c18400844f0f6439d40a5979e2f545eb8553034606940458b250ff62b0c43f8389171a2f4c1a78595044e02944ca8195812616e2052c47317aa2f5c2a585530a86153c0d181a5164a0cbc1a78595132a1f9c5e682e70102280c3b4897706320fb4052892d0e5a0f8c0ca81ae8e5b148c39647e7932a154c2a18171133e058c4bb890319d6074457684a681970b9c15680cb087518165c6887f0dee1f9a1c1c83d070516ce2d989fe87bb0b345e687e30b66166a078cbd5179a1f3c07886810fea1ba2078cbd513ee2e345e683ff0f9e1a044a183dd1266) (ReplayFast.packedGroup 6 0x20143fe82be85c70cb4212842282030de45e6881719be199c08042cf93ee2f5a166c55d19750aee1a882ba8593223c1a885f0857f0b0c1cc42bb877a17c215cc09502590ac63ec864311a90abe3fe87f7055d0ab638b8167025e19da147cbd513ee1bdc1c1428b979a2a4c4ca8bcd0dd208e213bc9751229098e5ea86f7120221f43044249807e192c522424186b220e211ccb250add08be23b8174844f2f5444b81dd164a2b0c4bf42259c6a37ec6f482a90b9e342435d82b51972292408f83371ce635e458b878c843f1d5c0944083810605543aa4101873e1bbc322810084332f5459288f51586183a109c30908bd02360468bd6841732e450f408d86a2102a03fc07f011908262f087a304ca28b42e94189979a1bdc07a823905c61a4c31e88f9094501ee0c4851680c7018c03d823c83e708146fd85cf157907b6488892f094107465cf80928393008c00f81e3153901b652e873f0d5e257c03641959a8a2fb20c3c4f1006e1754193884682f30fcc5f2415b835a1ba4296414d821e11ec07241359aee2f3471a888702ce1f94097c8af103904b61008bda825338d42e78984823f38d41fd82150ea232e46fd8de90b9e21b420f4117974a18c2083c2910d76038601b8e34818b1b541d185c71c6a0852060c08f0212037a052c8fd05f5025e23780de81170bc449c89d68107020c1204087828205e408f40819bf61352037cac1150101b635c862f067d01ae16f831680af1d743de4037806e01ba024c3f500ae206c63d8856806f2f545e7804906b2011c5eb8bd3065e00dc5e6848f0c5e2934036887f171a2b445a785e30f4601ac24c804717ae2f3c01b804906b22f342478a4d0c5e2e345a7806d15a22f4c43f85e30f4611cc3fd82c3114a229c66288270e5624944e9406b979e0d645e68bd308e6011c5eb86170a0a08dc2db89371246125c1e2884d00d501b65e7804717ae01241ac8037179a123c526862f10c901265ea8bcf17a60124023862f0cda08ba024cbd5008e2f5c045862f0c522c942cb8bd3179e07b455b87a305262e3443f85c71bf600dc6bc88510ea2173c6f4886d0b7a0cbc3fd81871dfa3d8c03680470c5e18a45eb8b250b2e2f4c5e781ed0f462e3443f832f0ff600dc5e6847301020b9c0248bd3006e2f3404080470c5e18a45eb8b250b2e2f3c01a808709320302043c041008e2f5c045862f0c522c945e98bcf03da2adc1498b8d065e1fec2398b011216266425483b90dea021a024c0971462113c1af843d13160fd44bc8499059e0f64024815b070e13345298366812f00dc5e682e7008e2f5c045862f0c522c945e98bcf03da2adc1498b8d065e1fec239849f0c460e4c5808565133212a41dc86f519be029422589790092025c3c340a5808e2f5c5c68cdf10fe022c3fd862f0c522c94580899906ce340c1498bd30c3e185c1ca84630836198424484311a5a293c10481f7073a1b3a036ce4913fe2a8c18580c515be02947c782cd00d903165eb8b8d10fe2c94580899909520ee437a8ad11142291a060cbd310ea225a052cbd30c5e27dc2f188a2812f027c5f98d2c81272b0463b895a80db3c445cf83f11fa63d3c7f18dc70e0e10dc4048a891b9204d438d4037806e2f5202bc7fb0e96215201bc05717a6269c0238bd7179e0cbc3fd803f059211cc314862f164a1a7c2b68597148628cc1658ca7108a2ad455b84ad006e0e2a02bcbd5008e2f5c02b8e73124e1c943178129022d015e0458bd505262f5c3028bd717a62f3c19784730ba2015c1ac8b8d0dee01b42478a4d010f122c66f406d808e18bc5eb887f19ae3f4c2e38bd3179e0cbc1ac81bf011637ec6f482a9189a1c4c2e78f4f030e11cc77e861f0c2e18a46bb886d0b7a29246bd806d0dee2f5c43f868308ae27dc370888d0e9e1c8c04b406d9f1e3d8c5608a890e36109c4108c2d02ce27fc0f683ff0e2239241618095053e1e8c097812d0149015e0238bd7011607fc3fd8bd3179e18bc592869f152e07cc02b887f171a250c37b81ed155e1ebc3d1806d13320ee441d86090cc22dac46c406d81161fec023862f0c522f5c5928597152e1a7c5e78b010d561eb424c89770d6a22643c180811b49015e04587fb0d3e2a5c0238bd703fe2f4c5e7862f00ae2dac5b28b8d12861bdc0f683ff17ca1ebc59c8685074a20d202bcbcf17ae2b4444e4051979e11cc01f83591361011e0288047179e11cc01f8bcf17aa0e243ba8bd2808f015c0288bd517ae2f3c2b6803f08e60b241c4821f00da2f4c107832f1416089402382cf107e2c8c3a684690299015e5ea8bd7179e061c028803f08e63bf4739887f0b8e022c5928f11059237ec1c48b8d17a63d3c03680871fa6282c2b68225041e0cbc16786bd018215d45918e4901262dfc29883f10dfa211434f8d7910a234045248b9f18ee03145928a5307123d3c028803f08e60b24421811b148a06e402b888d01ca3e3c0858fe31ec624ac03240c58ff62f5c5c6808b10fe024c1c48bd300a20b2401f84730ada0cbc0608b230a622c9411286bd111606c41f4854512e616c2060cbcd0e220ffc30289130f3e17ea043c38917a62f5c5c6847310fe022c59280510f922aac5b78a5919ae021c44484c117322e7450089fd077214ac254836506be22b4529869d01f61b0c4e28a27148e286421e8711042501b61c48bd3179e))) (q (q (ReplayFast.packedGroup 6 0x11477e8d7b0dee0f945e985c503ce3d347b181cd0fc2250c2b187851bce081c0fc89f91c92101437484dd0d763e3c6b182ad1335158e5e683e517a61f840f38bd5152e1a3437b866114ea1fec4a18be4858b14d46bb83fb006e38d410a8e7317aa0f945e985c503ce3d347b187e10c5e18a422b8f8f15723f4c1628751197201145248a0b1bd207cc3738efd13350b1631783e517a6079c3f085350c522ae47e984571f1e3f8c6bb83fb006e38d410a8e7317aa17147a68f630ac61f841f28f4d17aa2f4c2e285350c5e18a430f861708ae3e3c0f38ab91fa635dc1fd80371c6a08547398bcd0dee3d8c04c84c1152e337c59f84d7135a28fc57881951ac6282c6f48205197201145248efd1af6266c1628d8b145e04843bf8bce8ac73c44245854f1c922a845bd8de9040a32e45248a1f0abf2f3c5bf855581263bf45cf454f87e23f4c01b8e350a8a152e5058de88a8b35dc1fd8215179a081465c86bb1492287c0378dc70db20ab2234c0f10fe5090e2b68468810700dc5e78083078609ec4e9808f048514d65e687e10a6a140e0f385028a6b141c5ea8bcd0dee079c1f28bd30fc2341441d83830982183466f88e1141a0dfa03dc07b0a3514b66f481f28a4b199c531845e8a3b28945ea8a9710320cda287c9a91469140e0918d0483bf077c5eb4225844a2f5a118c23117ad0cde19b8bd685930b245eb4317862e2f5a15dc2bb17ad04ee09d8bd68317062c5eb420984122f5a196c32d17ad0fbe1f78bd6822f045c5eb4195832a2f5a27ec5cd17ad015e02b8bd689e720945eb44f1906e2f5a09fc13f17ad02160428bd689df1a045eb41d383a62f5a273c9e717ad10162028bd683ff07fc5eb44d793762f5a26acde117ad13366e88bd6898336b45eb42c185822f5a25dc77317ad11262248bd6895b26fc5eb44a393de2f5a0f2c1e517ad12863658bd684cf099c5eb40b981722f5a245c98717ad11f63a38bd685330a645eb447b8b422f5a23acacb17ad11a66178bd688c72fb45eb43cf879e2f5a230cc1717ad113e4a88bd6888b29345eb426184c22f5a21ec4bb17ad10d632d8bd687430e845eb443190de2f5a217c66b17ad108e32e8bd6883f26dc5eb42f785ee2f5a20ec9b917ad106e4768bd6828f051c5eb43f587ea2f5a207c8c317ad102e48b8bd68803169c5eb43f389ce2f5a1c0c38117ad0ef61de8bd687db16045eb43e997062f5a1eecab517ad0f666528bd6878f2d8c5eb43bf966a2f5a1dcc9f317ad0ede5b48bd6874f2e245eb43a591222f5a1cec89517ad0e664f68bd687272aac5eb438b97322f5a1c3cb9d17ad0e0e55b8bd683031d8c0c0436794520d461a88bd486430c8433140e38bc21ec2039c07301c50d6e49c829315990d467b185c5142d0cce034841c81b303644088ada862b11cc46d43118212042c65d4303979a23a45ea41df911e0d445ea81de85c32f3449f87f0851f241c153423b979e11cc1ad4231979a2f5434084ca83172f545e68a9101620d441de89430d260a3a09dcbd515220a3a07dc18b179900c647e803081e300dc55084a6817f25fc5ea40a5803e006c19282fa806700cc48486290066081c3c28bd706a228d43fe82c313ae0bc40d280a511ea068c1a28227179d02960198207014a18a43c28bd701e102965eb8351006600dc18a8a6914da29bc52f8a65017e00cc10382c313ae0bc43148785146a1ff411d88f70e3a2f4c1708a6914de297c2578bcf08e6099447f803117aa02942f283310cf204ec5758310817f0ef405f8bd317aa0d4459d80fb12e902fe33c80bf074e0efc32788c30e7208c4181872e862314d41bc42e185c200cc1038a35034606941618037068a29ac27786db0bf90b8636d8bd2859b231c4648606857b2f3c1958311046d00ce01981e68517148409088da84cb042c40541938b3a10d20c5c10b101906065e98f4d0b8a103a07dc4d70ca901de03b8bd680671a945eb8a6914de17dc55b8ab50dd22f3416188f118c61e8c2f885e501822f3c018c50b198a0b32002cbd701f600140c98a350402080c3b88bd706a218a4613846105e20b0c5d1894d145620ec2fb83070bca277c55b8ab50dc6157c0ab82d50f76147428f855509e60a2c0c082bd109a11ac24488cb014618e40198031124a286a002cbd70c52157c5d3829d000a197c0c5893906a225b43d18af7032625ac5758bd50dde1bd4546885904c902be05780ad05c10a765eb80fb93ee2f52002c29d0c52001203ac1570f8900165ea8a8d17aa13f42af8bd7174e27dc3c585e50a8e1e8c324880f000a125c371888f127201d422286f90e3e0ccc3ad8af514e101d65eb8bd513ee2e9c2a383510c0e0efc27e855f0f46197c0c5880f111e24e40c9896b15d62adc57a8a25102a03ec538891112fe1d6c03a418b97aa2f5c319888f06a2062c0efcbcd0e522a4449d828e83172f3c239803f0ac60b440c5892503be11f2002c55f02ae0014371435d97ae2aac2a34353979a35e43988216867f37ec1548d09110e07cc3a4870d1af10cde5ea86f706f22b12196c62f174a21da193c2a7047a179410385f083972f5c103835111e104665e784730332262c01a8118838f071c0e5851680c32f5c103806085730b0c5e982b916650c8e24c8223179d0c6623284a709322c445de832b179d090624c8241179d0c5e4f2894a8613) (ReplayFast.packedGroup 6 0x3e3c22185c51e9a3d8c0518099015200042838d050b520b0c0ed8a0b1bd2173c1f782a91a12358c0608cb90e921d5c4c285bf179e3bf452a823b13a60d046bd899b094e0d5419a8a3f1af201e637b8cde80d70ab402d80410c5e0f945e981e70fc22ae45ea8ab30896028c04c80a900020b0c30f86170b1e0f0403587e1000202a404c80a317aa0f945e981e7055a0104317844b1572016c2c783c105860bac10382a503a616a403e8bcf07a20d0424b8e15032a212a035cbcf037e020c1e883c504f6199403586eb03c5010615683e517a6028c00081cd0fc2079403c804102020004020807903ca0b0c15681e707ca2f4c5ea80a30a0e32ac2d481db01f6040e1e88bce81f703ec5e74101929224a43c28bd51a7e17940cf82c309ae2f3c23985f315622654130885d083e0e0c0aa82210622246c06f40fb892e17cc2f6831480830104592408197aa252c080404180f2079c05487e101f601045e7855d1a0a06744f84041979e079405180790102179400080fb0fc2076c0f38d0507062f541ed8cab07ca2f4c1e383b71fa60ab47a680a908e6090c6f488051dfa00f402080371c6a0aa410a81e71a0a0e0c6558f1117aa17147b1899509523e3c22f86f512ce199c66f86571ac628344d1829106fe3ca465c8a8508221bf409481d080830fd46dc84990c46028430883110082023c33882c1058a0bac2728cdf073e1bd430c86a317560f8c43887b481f70f945e98081078e179403c80371c6a07947e982ad17aa17147a68f63014602a400081cd1ce6252436b89290f0a11346f4819f040e392415480c5042a2f3c77e847301f6079403c82ad006e252436b8bcf1dfa00f42398e351bd20aa410a844d1c921e141618e73010217947888fd317aa0f945e985c51e9a3d8c05180a9000200440e687e1133226547c7845f0cce124c59f8103132a117c3338b3f179e31147c782a9042a081c2f28fd317aa17147b183d9070e041c0a0899508be199c59f83c7076e079c5ea84a309be098c26085c3146e26ac4d18379097e124434441419af2081465c86bb1492287c0a088730af1050656081671512371c4108390820f2f3c77e803d055208542458f111fa62f542e28f631ac623f41328291020e02842538b7f19720c2c2b2856909ea2b045f381551512059c27f8707104228a421383510dbd040e09e84d503b615e44d18d011e52292437e81d081f7107c1fa80a1124623fc4c68d011492295c7f183f101f63c446f482a9042a39246808a49173e13fc63b86bb14a2263c10286bf028e35e207dc0651f1e2ac413083831235020603c8bd50fc202043f081e70a0e20ea040cd3f0f0901e603c81e5055a079c1f28bd317aa028c0548001039a1f841498bcf08e6040c6fd8bd317aa0e2471a82b50ff62c947888fd30b8a079c7a68f6303ae22bc3ec873311ea24cc42f860310ae39cc22682f1128a35e4351869d058639243a883bd0cb2340435d837b076e090c5248a1f02ce1e940408ac11b8e1d8441088f30ae23db464780fb04860edc2f28bd50aba00c4230831102b21864129839f0d1503ee07d86de820725fc10940fb9dfa060203ccbcf00f224e440782ad03ce0f945e987e10be6086203cc07903ca0b0c15680a300022c945e784730be623f4132899505f6129c3fd8bbd09320fd2063c7d911ea217c42b86a3138626f42c4407980f2031c15683e517a602a41618bd5039a081c1d282b305be0bbc23584bd1562246a03cc7e1055a2f541f28bd30a6a079c3fd81cd07422ac403c813d13ea1a72063ca0b03ca0ab41f28bd301460264000801700221f845de8499018e150c0d381ab035205b424e82d301f610c427e40fb977a150c3fd844d03ce2f5441d85e503b605ac28b8515164e162c2bd85f9083e08b428e85f30ae5031e051800103ca2ef424c80371c6a0ab42268e49141637a41548c4d0d7637ec0058e73044a09d43fd83f10586123c7e981e707ca3d345e98f6317aa026400b87e110ee103408d82071a7e0bbc2f284f503b60564110821d04a6397442f886302ce1b9c06384991fc617143ee88330a2e14f41fa851d1f1e17cc50e8064818f10041a3838103620e7c0ec80fb092e06bc08180c704d22c9c28d8517028205ac0b785f8886310c429ac5f3179d14760f383a100f10b16414882f0932056423041e587ca2f4c20482ad03ce2f5405481cd0fc2079455c8ab11076196410382c305662f3c23985f30a4a122c4cc86dc855b079c1f28bd317aa07343f08bcd0dee14d416182c5055a0e2c1c38575058e28dc51d851d081220ec32c8d3f073a1e1415985a505e21a642b1451d979e14d473980371c6a35dc1fd8215141637a41028cb9149201147e982ad15623e3c1f882c51fc62f345ea83e517a617147a68f631dfa35ec28e85351ce600dc71a8d7707f608545058de9040a32e452480451dfa35ec7e981e717aa2f3437b87e10aea19841568ab11f1e0fc41628fe307ca2f4c2e28f4d1ec6028c00087851bce07e469f80651c92179461686bb03b615e40b3451d83e6250c3fd8c2d0a3a2bbc03245799cba2634490821d003a26ba2bacbd5179a2a5a2b7c6650c25158e15184050fb221a442d4405947228ec1bc8685163a30c2156ca0b07ca2f4c3f08abf179e2f545e682c5152e3f4c29a8e73006e38d46bb83fb042a37a41028cb91492)) (q (ReplayFast.packedGroup 6 0x2ae7a68366813f173c19a40878e0e2342031c9b3057d011e381870b0b8a2852001c04700062f4c04a85e100c62f3c23f832f0f0e05ac242898b006a127c3fd8465010e1e8c6624087979e2f4c237816b0f1e00d4418814080c70b0c09440478c5e2f4c5588047058611bc04a85e102522f3c197889702d60834242898b006a105c1cb87e10f1e036c29280e50aca010c04f80ab1062055403189fb047a2ab413c8be103ee021c0be8bcd0f12103a02fc62f0f09000e5e9800300be03bc1c987fb1622119431784bb17aa13f451886c10fc226644c98bcf164a079c09f83bd0f9e1bd426a85e91136113466f8661148e26ac1a48293076903be02f8bd307262c4433387fb08ca13f451880db8c5e10e202fc05f07262c4455884c7133a1fec3db83bc80bf0e4c02f8b111562131c3fd87b712ba036c0b6825301dd05b65588b110ff60e4c3db80db179e2f4c04a81a900be1fec588839312ba2ac426387b7105603be419843d02d9036e1618ab1072605643e3850d0bde072c2274003800618bc1c98296804b1fec232400380be1fec5e98393162200940f3843503be28c413e8003006e0254161816d01b61d0439e8c4917aa10e41d6866702b2264c25483bd0cb21bd452385e50cc20f8411e40db886a000c09c82c3012a09f451887fb08de2c440e983e501be22dc21c81a10cce036c0778bcf0f2e1b420efcb1109f905b6558899d02d9036e5ea81e7179a250c37b840f0cc20ebc0c481b1077a20f2012cb1109fa12ec5188bd303be017c01b8b110faa0b0c01287410e7a0eb40ac8250804b0b0c21d8bd3012a11bc06d802502521fa20efc39316222ac453684c683a71b0451884fc83a32a4418141ab87ba0e0c0d541bb920a177a0d5c815000905764ca8b2517aa1a7c1ef405f806e2f3c5e9805f179e00fc5e9809508fe0b440d580e502ba0e4c58884bb0ff61194317832d15622a5420683e7115603ac310405f99961dec10785d5090a017a0d5cbd3179e02543be856082bb06440b58bce82232b5c58040c18a820cec3f940b996022b246538a4a80e72f5451d8b8719bd00c60f385a90c2500165ea85070009006625983390fe6065459383f4800b2ea416780050c7e0e4c0e94005859e00c4402803703be2ea44ca82c3017204445e78019000a07846db81d1011e01ca05cc03705862f4c04a8bcf000a23ac5354031827220140ef8ba9132a0b0c54682cf14e212041ed878b0a8e38ac1c183dd179e06ac05c85ed14e60dec37980311b72247c0f6407384de08f2002c14f02b200144028ba9132a0b0c54682cf14e212040ae801903be0b0c2f6811100e612bc2ae8cbb109626545d481ab0bda0b0c54682cf14e21204060812505c105765e981ab090a2ccc04a832f09d62c444c587930f2d01ce5d482cf00e626545468a7114ee29cc4028db903762c841d38ca707ea0574290819483772ea42948be280e70f1c1f485f0800b00dc0ef82c3000a055c25d81bb17a617b45e78019007e15b403980050976074e0e98bce80e71fac03981ae83c31fac0d784a5011e08f20efc2cf175204e40f38e2b0b5207666628bce83a72ea40d585e51c89074625381af044606542ae860a83572ea44ca82c3151a0b3c538848117a6225c19780950bc211543c3880502d600d4563878f01ca36dc0ed883082bb2ea416185a9006e00640fc86128033295400c40b98a0e079c24082cf0dea288c05c8a1304362f4c19781df19be105c216849680330b0c2398019179a20140ae81ab00760b0c23985ed0c6e03720d5c42f17a6025401d80da82bb2654592815c81bb00ec02e80dd06be010c56a401988e6007400d8019035619bc4e641ab8bda142a0d4c2c30455069e0898a9709e102be1198229015d03e60fc803701f1039e00a8590819f033c06180e70cce1f4a09ac1e102690656588832283030c5c5ea416f87b20fba0adc99102b505b60f386b282d700dc15c41678b2e2f5a0a4c1f90291050616180e4827332ac1ae412d8c2e08ba094c0370259048e0f38d0482232ac44e5410784061892080c0370cd103ee01b8128818f00dc55040a9806e04e2051c0370a7501f65e782bd0d2d010623980950a25002e01b8e35042a0ad443c8dfa80030004020862f07ca2f4c5ea81cd0fc2282c6f480a08003000437882a90a9500060008e73008218bc0058bd50fc201f47f183e517a6079c55c8ab307e2122c7888fd31c6a115c7c785c51e9a3d8c65c8a49143e01bc5e78dc71dfa2e7c63b828516fe059c5508a408143081414880999af2358c035cd4500d500061f28bd317aa01043178ab31c6a079c3f08ab9141637a41548215179e3bf401e85070b522884682800b00fa0ab42458f111fa6115c7c784430b8a3d347b180a3015200042e782c30132079c1f78d048133358c060829101422dfc65c84990dfa024c5cf808312fa1bdc091893b152e130434f8b2509fa268c08880b91755020e71a821e80fb18a4020406b88c63482005c06b0082002c3148e7307ca2f4c5ea862f156638d46fd82b50fc2115c7c7844b055a3d345e78efd141600f46f482a9189a32e45248d7b17aa2acc71a8dfb056a0aa46268cb914921fec0f38ab91fa617147b18293164a031c4cd894b1af207ca005c3e517a62f54020862f156638d40358dfb00160ad415681e70fc22ae43988fd308ae) (ReplayFast.packedGroup 6 0x185c30f80ed11fe142c14581af065603de59280b881db2f54546899503be106429b89c1097100d63f78106801f2f3c01a8bcf06c611cc3148021001e014c2ae81e7164a022c1018847071e0c9400087fb09620d84113810912ee1f6442f893311ea215c17886a308f9022e31482c303ce022c1578969144a02fa029c0350ff6014a075c5010331014e1b184730c520b0c22e8001164a033c423808b144900d631481411292000400281dc801f00d424b8bcf034a003c07680eb00a600143148afa80a70b0c0f9840d13ae18bc30a85330aba0cac079403597aa0044006814d0042014c31481a50586046c1c087db179e18a40d281b503be079c0078035077611cc30386ff12ea11c40d6840d074203dc57d40538dea014c0d280210c5205ac0da800d002205340ef81e7156201da0b5cbcf001e070c57d84e880a7014c5e7410783be079c083401780062f4c31481ab0586081c283814d13ae003400b414d840e141c28741078982159a079c1df03ce072c1838bbc802f000c3148bd3035602541a281990d4e03cc08340138026005c100850e824f2f4c23f809500060b0c093402197a6025400182c3179e11fc3148363004210e40b58127801e00d4093414180a6276a010cbcf17a611fc04a8141000600145e7836317a60f4c314847f065200842ac814d034a068c1a2846d0c561f5c24984250a7e0c7c16f86d0829b2f4c194800307a611fc04a82c3146a07cc0fb820105be10943158417068a176401a814d17c1050624b8141006a05aa0fbc1df05860adc206862f039507ce30e82ef081900865e78021000507b634c873b079a22da0efc1df05322f4a0f2c34b0f59077e0ef82990005077e31487e1053a0d0c5e741c98c5e14920e1c7f70e66001431480cf8532079c57d8b250916033c4a341ab8022005c1ba87e8816302dc5e686990161063e2c184af031e0584291893c832b17ac13841758bba05d204fcde9013d0016002803303550086010801d06560bea0c7c687042202240c78198830b237c6e3854c809301245eb415f8ab62f5a058c0b117ad054e10381f911a5053e53b8934808f35ec3908046825f2f4c7a68c2d01f502ae0558bd2823338d44d2894f1105013e02784a482070fec10a8cb91a0204bc10b40fd8f2a066207dc1df17a903765e688bd0c19027671a830d07d61c1c54d88ba811b2f3402a80fc80f72f3c2ae883880bf07e402f405d84ee2f5201dcbd50073049401d84a70976000c0898cab1c56023403d80fb050600e201dc003022632ac2a387a3013a00ec0018113100a11cc655854700ba000c0898cab0a8e0e0c1ee81b9011212a455386f305820bac085804d014e186202ec05d08ea0b0416b80dc813b00ec0e78003022611cc6558e2b091602745e6805d021602240a0409d83ce141c43d81a680bb079c081897702ca0174041c98b064a000432840398006044c01c84c11af100e601c8de9040a141c01b8e35007237a415482151972079c77e8bcf007a000c0898cab099216a40418cc51af6027207dcefd179e00f40018113024a1f740af81691722079c37e84a101f625dc04e8103979a042c02682eb0acd03ee00181131956151c1c1878b076e2f341ed88050a0e2f3c239864701f60994085804d123a1074175896712221864254892f15fe36e42d540fb9dfa2f3c01e812517221bf404e407b824a129c0468003022632ac03d81af179e3314071c5e50f1501ee788833b0a0e01ec5e68102813b32ac01b8e35007237a40928805035e0c641ee80a1179e3d8c6558125100a06bc18c83dd1722000c08985c5011a079c01c8de9006e3f4c0d58f8f01f632ac0928805035e0c64001811303ce038c0a7811908e6027408a804106ca1e3a08cc7830f16283c66f839f0dea12e40da85cb033103ee7a68093173e03ec28b897701060a441028d631af2247420e8d45079d02860018113055208540508cb88107173c0418de91956130454283ee81f7173c01b87dd02d212846bc8205010605bc542408d97aa079c0018cab0a0e13241c1808d100a2f3c77e803d0b1e3c4401c8de91fa604942e281130b521e2c6628b91035e1bf40ca858509521bd401b8e35055208546b18291197232ac0d58f8f00063d8c66f8a0d141e12b47a68a850822024c07d8b9e811b20145e78cab0006023424c876d0b0a0e0c254896717a902364028bcf183616342be8cab024a088c0d78155168a07242f285d70bba199423a858d0afa20146558003179a0bac3f7848905121a8c28381e7011a17c420e83b9099900e601c81c3023100e60928039094e054c3d181571956000c27c85e517aa044c3c54039807204660a98383024a2f3c6da8473023206e432584b909520dca0a9ccab0006141c0f384c882332f3c01f8a0b02ae0b440c28153105a129c0d78223096a04620d5c00303562ea41cc854683c7000c5ea8f630b8a01ba092c125179a04245e78cab0006141c0f382c3099205bc425417780061e744ba8176824b000c5ea81131956201449d84750dee140c35282c3011e037c084812505b907860018cab07261024046408792ae021a0efc5c50f4d074e61685da808f2f547b180468353269438041a182ae0b44475880082fb18bc159417995162a7c0bc402d907200b411b81bf0c260f14332416d915625ba077c43712aa176a06dc1651261)))) (q (q (q (ReplayFast.packedGroup 6 0x29243698275006a2ac431785f31c4a3c4423981d708521fec59281df0586079c01080cf1dfa3f8c5cf801f096a013401a83d9002a0a4c00381d703be0e941ce83bd095222cc24581b0809b20ec2f288170cce14940b6804d1315007e00385230036007c29c81551fa62ac47c7862f03be0b0c0f38cc50bca17842eb883b1e9a081c1d2839d077a0cb40be84a9083e0b7c17784f714ce108c63b89751eca0192026c08900d100d63fd800703be2afc5e7804d179e005459281b51332014c0ef8abf016e2f3c4cc8015164a02cc205869d016a00dc00388731c9238d46fd82b51a020a4c0128e7314921b4c13a8efd1af611cc0aa8fd303ae10a43fd87310586173c3d185ad1e9a148c5a284f70bca0cc401a81df157e2f3c0038155016e266400a8b250166102c3d1852309ee0c945a285e50c5201c201ac0491bd20cfc0e980351f1e1fe40af8d6312c61d842bf8709030a15c438d8c8f03263db41898f651af20de432981ec80a70184578808b00a5013602687a307ba0aec2f28cc4809b2c940ef81e70bee19e467983a5073a17942d784af168900d601b88731c9238d46fd82b51a0229247a686d304ea35ec0eb842903a630b40ef899b15123d9438d8379084e19ec4cb854c804b001c0ef81391956048c16487a30bca076200ac00703be009455f8155002a048c16487a301790056012804d0b1e020c02d848f006e001c0aa82eb0046006c16181e7001a00540dc820301121f044f48309054e08fc556807f17aa185c30f809b0b522f3c1d2835904f62c9425483c1083e25dc2cf8034810702145e7404d806e2524739800703be00940aa8e491c6a21cc36982c303ce3c4402681b9040602243e08a6b023a002c153823f17aa185c30f8f4d1bd2340413c827f0bca16a45248679074a09d471283dd1dfa2f542e28f631582077c55f8fd3000e075c398803703ce39245cf8c77012603ec7c78571017e03b438d84c31ac6323c6bc8a850105013617580bb000e077c0128abf02aa079c073802503be2afc4a4819f164a0132073c2bf040e0c1c41d80bd8bca148c3aa8bce817726cc4f48527179d027619e84b3038d021606d80010635020e04e8f6c809b001c5e78325039a055400f801b03be148c33180b90bca266415d40258c5e32ac55880850f8226cc0078bce804317742b4812c801f00041af8982800f003c026838b07b218bc012802103be079c1498bcf08e6001c0268ab10c5e00945e785f30ff62c9401081df03ce2b8c0418d7912861c12041c00f009a2ac43178025179e17cc7888efd1c9200dc05d8225173e00f46bd8de916223f4c7c78cab1ce637ec0108e350a5a21b438381190e86020a003c4fd146226644c980070a4a0ef425487bf102d02ee0078b111fa601345718ab10c5e00945e785f31e223bf401e84730ff63e3c6558e73006e38d46fd82b5164a00841618e49009200fc336869f124a3d346bc8b910ea21bf435d8daf09fe03bc041ca89038203ec213404d801e1fec026806f817a02ec1ee85ae809b0094007802103be2f540268b1300de001c34e813c80df2f54037861f0c2e00940078bcf08e61fec01081df157e2c9401b82c31c9212645898007027a02d40da89990b5e329c0248de9044a020c42380e71e9a03cc77e8bcf007a35ec4cc8bd50b8a3d8c0ef8abf1fa600dc71a85cf01da05bc7c78e73067e266a079c8ff0a160a2c27d404d8ff62c940ef84fd160a266425c804c81cf11cc01b82c3012a0cbc2f08bdb017201042908332810711cc000817f06be0e54462406f804a003c5e784730ff62c9401081df00de2f5409e80b513321a742d784fd1626020c000817f115a2312041c1df17aa04f434e81b50586211c03883c713122f543fd8293164a077c0f388f510aa106c504881680e3077c5ea813d0d3a06d43fd8293164a079c2f882c90da20bc447a8ae906f2230466f406f804a003c01081df0166013615d83b7000f077c1ce837b0ff60a4c59281e717aa122c02686f5146e28e41bc8a4714ea28943ec814b000e0e144a286bf0c4e07c427e404d83be079c2848bd4804b2f3c1758025001e149c5ea804d08e600840ef82c303ce0d7c0008983000a2ac407682b311fe142c183831c809b00e4368402597aa149c239802103be0b0c0f38165004a3d3404a8345008201c451f866f19be0e7c0738140804b0084007862f006e077c55f8109023601ac6bc8f6307e23f8c01c8e730b8a11cc7c78fd31c6a0b0c7248025131a2494369803f1bd20aa410a8d01149216fc1028e250d76272403740258a4e059423982eb0586009400e810b009a19bc083808912ee1eac0418198804b2e44007802103be18bc55f81090a4e3d8c01c8e731f1e079c0d784a707a20cac079800f004212642b68de9004a392415480c51e22077c2e28abf1fa600dc71a83dd014229242df816b9c4a1552079c0f304460afc3d187ab0d8a06e41d287a882831eac3b4406b83be13bc035411b801e00840ef862f157e042401b852702ca3d8c01c8e730b8a187c23986171f1e3f4c71a82c31ac623fc285828b06022e440d7821507a20cac78881410f460f745de8a050aca37a414880a10416292408d8f4d0aa90506317800f00420b0c01c82eb03ce1b1418283a5073a1ea208dc0950bc20d1414f810d05c5042600780210c5e0b0c4ca87fb088e) (ReplayFast.packedGroup 6 0x46000800503f20b0c00a8bd3073227545e68bd51522275c17482db05e2265431980370ff628d401985530a8629c411c8481179e29540168011064a0224287401580020054592800317aa2f3c4ca846f012a0b0c19787fb0e6a02e4037838301e2246c014401580022f545468bcf132a11bc0028037012a07e416189d5179a1a7c4eb82e9054e120c00a832f07aa125200ac00103f20b0c01b80c7054e129c257824b049e161c28c400d800200dc0fc809505860a9c135890d018e0d041978a6b08fe06fc006879109a2138c2b48823002a256200bc001179a07e416180371046041424b802b01c90056620858b0855004600081f9058600dc03d8822801b000423f85050c01001e000803703f20b0c41183c88003003400181e703be005441d80011e9a283c0038bcd03be079c03c8bd480032f3c0038bcd0002250c006800303ce077c00a883b076e0dec23987fb002e004451883590d3e2c940bc81e4802f005c7c781e703be00540038bcd0bee0f741c1801f0a0613747398d63006e38d40038d7707f6085400087511b5e292402285cf1c921aec6fd81350dce003400181e703be005441d840907e23f8c7e980259b8e078a00fc00717aa1f3a00bc1e703be00540038bcd12862ac42fb83dd07061ba40e88bd480133f4c0e0862f0e350006006800317aa001c5e686f703ce077c00a883b08123f4c1db837b006e38d46bb83fb1c9203142608cdf140e283400b8f8f0002079c00681df002a20ec0038bcd0d362664403801f1b720efc3564001807e0024586804917aa079c00681df002a20ec0018007179a1bdc66f8a07141a005c0b28a0f098218bc65587c1004a28c44d684db0d4a00041fb845f033226cc1fc878f081a10fc09b82ed093500960068cab0c5e1f040f381df002a20ec1df803f1636000c0038bcd17aa1bdc66f8a07141a005c54b86ad0ffa239c3b28025179e1a5407a80db1089012622d87a50bee01ac02b8d631ce6040c524827509fa000c5ea85c51ec626b4788816a807f2f54006800303be079c0038bcd0dee337c51b8a97002a20ec1db837b126a007c34a8764803f00340018a37000e2f3454b86f703ce077c00a883b076e0dec49a841b0546051c0334017802a00340018007179a077c0f38ab1132a239423d872700ed00560068003000e2f340ef82c303ce081c1d2839d17aa1bdc27784c1091601cc54b84a919be0ef44708a3f146e005c17b85a51b72007c0da8f4d012a11bc00a8c35179d007e00f8f8f02b61ba4074814f0eed007e0038bcd09de0ef40da800d00063f8c5ea85c50dee3d8c2838e73073a0e941038e4903be00dc71a82c303ce0bdc55f8fd307e205940bb85451bd22f3c07e854e802f000c0038bcd12860ffc592852b1862134c0d34015858602540948344802300340038bcd17aa07fc4a186f70006077c0f3862f071607241318a3b146e005c0038bcd03ce1f6443482b1163a1902007cf4d13350036007800d009a001c5e68943003e001c5e681df101e20645758122801b001c5e686291286079c5ea86f7001e0034008814d10a6139c1bb8049001e003400888b9029a001c5e6894303ce2f5437b885306ee030c0e78015003e003a00ac693007e1a945ea8007179a0b0c3148943029a10042578bd3002a1f740f386f710a6117c22e888103660fdc32b88f905460fe44bb879f05fa127406f82f9011e02b425385f90a2901360038bcd0c52250c0f38bd50dee0034008814d10a6139c1bb8049809211bc5e981808093001c5e68bd50dee077c0f3826311020f5a01fc0c3000e2f34314894308de22040c4401f86ee06943148549179d00565ea8007179a250c0f380330ef204ea007c007179a2f5437b82c31286077c01b81e7001e001467c80331522004c3bc83b106061f6410388d507c202c40c581cd03320224153400f802a001c5ea800f002618a41d58bd3003e160c1b78007179a1bdc314894303ce06743e086390ebe10cc000833d06da1dac65984e10a2d007e5e689430ff62a5c5ea8007179a07fc37b81df03ce0b1c330868d146e29d437d8aeb163a14bc1588017880a29ec19b400f802a004c0038bcd17aa1bdc314894303be079c54b8cdf0cc2005c3ec896508a2003c0ce86390ebe007a007c1df08a2001c5e6862912861c3c1ff879f179e003c23980ea802f001c5e686291286079c0a981330f0a28d43fe828c802b2f540038bcd1286077c0f3850709422a5c2778303121e1c9445e834d1a41001e00381df006e0b0c0f3801517a6025400b8ab10bc201a44fd8207039617dc0aa8281041212345ea4017802a000c0ef81e7007e179441d85070026005a01fc01517a600dc04a8007058601a400a800317a618a40d58847040608043b88407024e2f3a01ac03705862f3c5058473007e00841ac8199048e2b52012c1df003f000417f4015979e00d45588f8f07160e1c3178015052600947398e49006e38d400388730da637ec15a8d01149209d43fd8b250586173c2f9800f1e22389400f80b3036a266434e88470da20bc416f82ef10aa21840248473000e075c0ef81e706c6072440b4049827e012477e8fd31bd22e7c0aa8021067e29ac0fa87071e9a06a44d28a29151215341c8401f83be079c00f840910760ef420a8bd4803f00dc00388731c9238d400a8dfb056a340414980251ce6)) (q (ReplayFast.packedGroup 6 0x4bc3098155008e18d421381bf0c3613b4004401987e20062019c267164900c600087b3006e0b0c0fc8031011229544114031800a0004018833d06de18a42438369116207e41618037095e1ecc0cc89a90096155c0a4856e8063001400081f90c520b0c00e82af06de121c1b482d50b0612bc3f984690aee147c3f681211282241c47d85ff061e24fc4338be4803b0004319801c805f1a7c5ea843509de037200ec01d179d00ae0008dc9119a2e42012c00700020fc47f182c3000617144cd8f4d012a04042f080f9010d007601d800103f20b0c1728169006e0adc01280590586163c1ac8037003900960638a55094e06bc41184a502aa02240c1809d01b50076000883912b2133c3d584d10112007a00dc01b004a00ac00e401b97a6000c002801a805700440f3873305260602012c00506de123c5e78473096d004600884af00222f540128bd30532141c16183890002160c01580011282097c12d81ba80572f543d989410c2617944b04025802200145e6801b891e104a008c001024a250400181e1094e2f344028cab00220b0c00d8f4d06d6178404a8097021a043c0128db1093200ac5188371089203043438b028057001400089411b622f3424785e708720ff4201817303b606bc4ac81950b9100960008f4d00222f3404a84ab06d612d44e38bce8037141c00d8dfb003b00ec5e7401b80022f540088d6306a635e41fd86f1006e38d465c81f90b9e09cc092894103c214e465583a3179a1cc453e8757154616fc00c809f03ce055c3a285a915522b6419081428033001c7e98fe319561b9c012401180022f341738001003224140088001179a2f54053848f1282006c0008bcd014e008c5e7834106b200045e78473179a123c3c78ad50f5603344ac80ff0765006e02781af00360014000836f136a05542478bcf088a17cc01585511622131401780a50331006e0028001136a2f34001803705322f3c23985f306b22604015849903f20aac06a81fb005e032a008c001000a007400d87a3179a213c08780d10192034c24780af006e25640fc858b0af60ea40088665097a05cc096402d80020b0c547402b800200dc0eb87f7123a312441487590ea60a540fc89e102f50076000884f01a203244a0803703f2208a00dc00100322f3442780d10192034c247808d120a250400d85e117a60a640f383568037006c00087f709661a1c01b8613047e0a1c120815909b213443c9401b8fee00dc655801b0039007e4778000803b00045e6848f1282013c56781ae8037000406c89588033000400c800319560a6401b801d0056000400e801917aa000c14c8cab120a007c0008bcd014e0a6401b880f1282129c6558157091e068406480ff00aa1eac016856b1022006a016c4f90a0e045a015c84f0192068400fc5070c7d0076000890512821e8c1c9801d0032000c5ea82991956038a00ec091179d006e000839f1282129c5e6829902ae0b4424785df0fe6256449685f504aa09744bb81af15c20c9c23c81eb03d2032406b8a3f0c6a03fc1cd81ee803300dc0008bcd05e624144a080010f66063c0d7401580ea0002008c28f0001001e7c7800595620004003800503f20b0c00882b3088e115c22c839517a90046000800705ce2f345488bd4800f001c00889950ff613ca003c001000e00140fc82c3002a11643c087fb179a1c8c39384b905962f3a00ac0010056001c0028011132a07e4161801508a61e143c087fb179a1c8c39384b9098e057424c8839003d00560008007000a07e4161801908ae1e043ea8bcd05d21c5400a4019800e00444ca8bcf08e6119c30f8019002b00040088bcf0ff600842398a5f018e00545e98399132a00b42f28031179e0b0c00d801d0d92010c18a4031894e03dc000803703f20b0c198832b0ede208a015c001000e0014008899503f20b0c17882b306fa111c30f861708b2204c015802d000200ac5e7800503f20b0c17882b3088e297c00a8bd3073200dc2f2803106620cac3b78029104500c6000802b179e004400282f106fa204c0fc82c30566185c30f8447132a00c4000800505e20df40088813132a148c07b4031851603da016c001179e00dc0fc82c308420a2c07b8001006e07e42108bcf058630f41958893038900ae008899500331c6438e84b90e69001e4ca801109fa265400a8bd3073229c40038a7300021afc45f837a800f00040028011132a00545e98bcf0ff60e645388a790902031c01b81f9058600643fd8d630602001c6fd8c4d005600045e7835914aa031c0088995000e129c00f883902222c9c0604019805a11343dc850b08ae116425381fd0066149c03187ab00320c943288bd512ee0b3401840338002031c253803703f20b0c39a8b250f4630ec20f80b904460cc40d786131046075c2f2865306f22f52016c001132a00140fc802d05ca1e141be87fb08b200045e68995002a2f4c5e7839914e21204063817102c62c9434f868f0262107c29881d700f900b63fd82388057000477e8bcf007a001473980371c6a07e40058cb9149235ec0088fd3002a3d345e985cf179a29f422687b9110e115c6168bd5063603bc2e282491bd21104384854d0ae200246478598803f00045e78359018e274c4da8be4800f000400282e506fa07e43c28457179e0d6452a80c7132a163c18d84a71366022400380c11071) (ReplayFast.packedGroup 5 0x17140898f6303f2079c2458b7f01263d3404a890d008200b451f825704b2337c28886f7022a005a004c001006e0384006801b089a187c31787b900262f547b18009012a07e400582d9058639cc409806f00420e4c2da40219fa626846f480a11dfa008a00dc001006e03840098003001202540fc800b05b20b0c7398025000203846bb801303f2002c73982e505d21d441058cb91492006c01b8001000a0ba4004809508de07e416182a1005a2f6c12685cb179e262c01083d50f1e1fa200dc32d00350096159817d0c3e26846f4801d1492295c00dc00d164a3d8c5ea81671dfa3f4c0124013800a000400481f9002618a451a81a50aa61fa2004c0e1000200345e981f900160b647398bd51ec600245bd82f500be1e146f4861f0ff62c9477e801b1fa600740114009964a00045e9800913aa2f540fc8bcd0d3e0b0c4eb82f1146a1ff4089881909a60d3a011ca4914ae009200ec0e117aa32e405081e7040a01746bc401b87262c44582400981c2003400380011fc62f4c5ea85c502263d8c7a681f900160b641618e730ff62c9477e87070032292452b812f1582109c30d800900da059c1f980ab0c5e05f41c583871e4e3ca46e58a51089a22d44ee89a3179a21841c683ed0c7500660708b250ff62f5465c8ac309161d446bc8933034d00360068f10801f27546bb852c801b0a1c0068019001e11dc2b581748033003430b800e802337345c8802b03d2299a007c00106d2063406380a303f2055c5e78051006a11cc136852302c2060c51e878e801b0a1c0188bd50006044c01d862f001a2afc7e9400d800e0044739801d1bd20aa46268dfb0e2600dc71a8cb91492011401d862f17aa00c400185c51ec6003400e80310ff62f540018943091623d414981a6801b35e429686e7179e3bf4006800e802300ec317801d1bf637a41548c4d15061c4c01887fb17aa000c0898011024a006c01b8d771c6a047c65c85bf003200040928a55094e004400e893f0ff6055411a8be48033274c0198019001a2f3a00ccf4d0032008c2178d6280470004011801d1bf6004449f809f1c561b1c4ac8b27144900ee00e803b00362c94118403b800a0004003803b003a37a41548c4d1bf61c4c5ea8031006e38d465c80030b8a3d8c1f88fe31ce6113416181f906d201145248d77090e17fc29686e7179e20e41e18021001a15947a686351b8e01943b38fd280770014000801d1bd20aa46268dfb0e2600dc71a8cb9007600045ea8031006e000c0898cab058607e452a861301c500ee739844d03f201145248d77090e17fc2968001000e0da406381f9058600c45e78efd14aa274c1e58021001a))) (q (q (ReplayFast.packedGroup 3 0xffc14d8145080a233a003c0070ff601ba003c00101c200dc003800d000639cc0088bd502262afc0638fd3091607e40058cb91492082c2e28f63002e00547a6855e802f03840048e730022173c44380131bf6000c5ea81131bd214b43a48098802303840068001000e004c6fd8b2500062f542e28f6303f2002c16c85cf1ce61d446848d7705521ee42268de90c5e185c30f8191037a06dc00c8167030e02a45248a571dfa3f4c7a68b9f014600440494013801a03840008b25000607e400582d91ce62dec172805f02d237a41be8167003a066c0cb81d5179e3bf47e98a4914ae2e7c00380370002031c239800317aa) (ReplayFast.packedGroup 2 0xe002800100062f4c31481ab09562b4a004c037000e000c2578bcd17a600542f0809508de0ffc38882c30b4622dc01480df003e36c43cc815902aa126437289e30255001e00080e11ce60024003863302a2003a003c00103f20b0c0018bd502262c9400980070c5e05f41c58387089a1fec17888b5179a)) (q (ReplayFast.packedGroup 1 0x44c31483bb000e000c3fb81e706b5002603781e70a0e24e414988f5099616a417382450101001600380010c6600e2001c003000e2f545e6802f0011) (ReplayFast.packedGroup 0 0x65ea8bcf000e00dc001800103f20b0c08980050fee32ac59280090006))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 19, ReplayFast.get4 done.1 0] = [0x840000090000080a00000000000000400a0084000000820000014000000, 0x840000090000080a00000000000000400a0084000000820000024000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x840000090000080a00000000000000400a0084000000820000014000000, 0x840000090000080a00000000000000400a0084000000820000024000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 19
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000090000080a00000000000000400a0084000000820000014000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x840000090000080a00000000000000400a0084000000820000014000000 (by simp)
  refine peel_all [26, 28, 53, 59, 86, 91, 101, 103, 114, 173, 175, 183, 204, 207, 230, 235] 0x840000090000080a00000000000000400a0084000000820000014000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000090000080a00000000000000400a0084000000820000024000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x840000090000080a00000000000000400a0084000000820000024000000 (by simp)
  refine peel_all [26, 29, 53, 59, 86, 91, 101, 103, 114, 173, 175, 183, 204, 207, 230, 235] 0x840000090000080a00000000000000400a0084000000820000024000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
