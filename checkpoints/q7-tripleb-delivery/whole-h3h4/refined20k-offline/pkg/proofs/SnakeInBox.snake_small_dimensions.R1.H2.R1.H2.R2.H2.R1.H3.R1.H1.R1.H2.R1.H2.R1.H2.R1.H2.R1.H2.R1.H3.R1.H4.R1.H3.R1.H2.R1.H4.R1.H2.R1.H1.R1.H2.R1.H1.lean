import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18c7112ae)) (leaf 0x1822fc5789f)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744a815) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a23346288d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x18628c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x720dc1a833)) (.fork (leaf 0x1e62ec59893) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b235c4b857)) (.fork (leaf 0xee1cc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12620c09803)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c634c61883)) (.fork (leaf 0xc217c2d84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ea1d439835) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x87)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3446784f)) (.fork (leaf 0xde1b43584b) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45a899) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1b432863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3946686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43683d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c457831) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12781e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e639c71863)) (.fork (leaf 0x1a625449883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bf)) (leaf 0x2023045f8a1)) (.fork (leaf 0xfa1742d81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b45282d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14227c4e891) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1942a845)) (.fork (leaf 0x1ea2d452895) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0xd619c31823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2844e895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e43a859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56831) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a224446889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842f859) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d42a835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x79072)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6584f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629c51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1d436865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235464859)) (.fork (leaf 0x20220438861) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c456831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ae35469893)) (.fork (leaf 0xee1d439863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea394628a5)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822f45a89d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b7)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xc21742d855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1de3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce19c31847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x15226444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d452895) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x13a26c4a81d) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae34c63857)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc568a9) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x10216d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023846c8a1)) (.fork (leaf 0x16224447889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec5583b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1be17c2d857) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5d03a)) (.fork (leaf 0x1622bc558a7) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac2582b) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e634c59873)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec5983b) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19e3346584b)) (.fork (leaf 0xda1a432845) (leaf 0x120810))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a233448851)) (.fork (leaf 0x1021c43786d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x105145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722c454889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1a626c49883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x18e31461883)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b22844c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d439835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e460881)) (.fork (leaf 0x1da2c45682d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1be344678c7)) (.fork (leaf 0x1d21a433865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844f899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15626c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1c61cc35863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2844e81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x102a03) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1541a815)) (.fork (leaf 0x1822c457891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca35462845)) (.fork (leaf 0xd619c32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be3646b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2bc4782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da374668cb)) (.fork (leaf 0xea19422825) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be3746d85b)) (.fork (leaf 0x14622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762d459833) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635469853)) (.fork (leaf 0x1e61d439833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b3)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f636c6985b)) (.fork (leaf 0x15224444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2cc52895) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2744d895) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x18620c21803)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca29451825) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5983b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee39c53867)) (.fork (leaf 0x13e2744d81b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d432835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x5702e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3184b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844e891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744888d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ca19431845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3345686d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x202304588a1)) (.fork (leaf 0xc21742a81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d439865) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e478881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c22844f89d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2d44a835) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x17a2844e88d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x1a228448889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842e859) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21dc39857) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x2023c440871)) (.fork (leaf 0x17e2ec5989b) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba334658c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e2844f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23646a859)) (.fork (leaf 0x20220430841) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762d459893) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ca31452865)) (.fork (leaf 0x1aa2744a893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17a2d45689d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bb)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1742d855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc78881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1922a444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2d452895) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xe61ac33863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x19222424809)) (.fork (leaf 0x1622bc56891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x12681c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d42a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x6a054)) (.fork (leaf 0x1622bc4782f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6584f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744680d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2ec5583b) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b63346588b)) (.fork (leaf 0xea1b432845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043e861) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c456891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c436869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x13a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1da394668c5)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a631c61883)) (.fork (leaf 0x10615d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x13e2744d893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235462895)) (.fork (leaf 0xea1cc32835) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xde14427847) (leaf 0x85)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21a432849) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1822844f891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x106605262))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb215c2a853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0x10c163) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a2544681d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43a85d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x13625449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822f45d8ad) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xce19431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc39837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43582d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ca1d432825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be36c6985b)) (.fork (leaf 0x14624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e635469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762b45582b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18ff1862e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1a433863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b634c6585b)) (.fork (leaf 0x13224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744d895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c698c7)) (.fork (leaf 0xee1cc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762cc5583b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2b84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d432855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3446788f)) (.fork (leaf 0xda1ac3184b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbe16c2b853)) (.fork (leaf 0x1722d44c839) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4568a9) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ca38c62865)) (.fork (leaf 0x16625c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x63e)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c63867)) (.fork (leaf 0x1722644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b235469895)) (.fork (leaf 0xf21d439835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1822844f89d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15623445883) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2944a835) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1d232463889)) (.fork (leaf 0xe619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a81d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021e434839) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc35867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ce394718a3)) (.fork (leaf 0x16228448889) (leaf 0x134838))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(finish h)⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f821) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c69857)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2fc578ab) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e32c4784f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1e638c39863)) (.fork (leaf 0x17e2ec598ab) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346588d)) (.fork (leaf 0xda19422825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be2844f897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646a899)) (.fork (leaf 0x20220438841) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x620bc1682b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea39462865)) (.fork (leaf 0x16a2744a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822f45689d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [49, 57, 113, 121] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b9)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7e881)) (.fork (leaf 0x1da2b45582d) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce19c31827) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19226444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1722d41c835)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce33c63847)) (.fork (leaf 0xe619431823) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744d81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15222414809)) (.fork (leaf 0x1822c4578ad) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc35867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x202384688a1)) (.fork (leaf 0x1a224447889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1762744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d432835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x6604c)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c6384f)) (.fork (leaf 0xd618c2582b) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xda1ac32863)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1a432825) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23bc678af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043e879) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xea1941a825)) (.fork (leaf 0x1822c456831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22c454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239462865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2ec5683d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631461883)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b22e44c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0xea1cc32855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21a433829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a899) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b234464889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17a2744a88d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x104a07) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee15c1b817)) (.fork (leaf 0x1822c457831) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639471863)) (.fork (leaf 0x12e25449883) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b435865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x15e27c4788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3346588d)) (.fork (leaf 0x1ca1d432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63746d89b)) (.fork (leaf 0x18622c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1fa2f45689d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b5)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622b45582d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3746688d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19224444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ba2744d895) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1762744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d42a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1c22844e891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1b235c2c857)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19e3346588b)) (.fork (leaf 0xea1b434865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234466891)) (.fork (leaf 0x108a0f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d22a452889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16626c49883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de39c71867)) (.fork (leaf 0x1722844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e470881)) (.fork (leaf 0x1622b44682d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233c658c7)) (.fork (leaf 0xd219c32849) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x14227c4e821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19623c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744681d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc54831) (leaf 0x15a6ad558))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3382f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca33462845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de37c6784f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023e440879)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca1b432825) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1be2844f88f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b23544c859)) (.fork (leaf 0x12622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2b45582b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bd)) (leaf 0x2023045f8b9)) (.fork (leaf 0xba16c2a81d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc70881)) (.fork (leaf 0x1622b45288d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11e23445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20230440841)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232463889)) (.fork (leaf 0xd619c31843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b875) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3582f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x16224446889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0x10aa13) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1942a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7506a)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c6588f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62f45d89b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1b432825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4d897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043c841) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde19c17827)) (.fork (leaf 0x1622b448831) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c436831) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1da39452865)) (.fork (leaf 0x16a2644a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2d857) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2744d88b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc2a835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3446788f)) (.fork (leaf 0xde1b435863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x106605408))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xba16c2a853)) (.fork (leaf 0x1722d454839) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1a432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744a81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43685d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e639c718a3)) (.fork (leaf 0x16625449883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45d89d) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xce19431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xee1cc33857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca19422825) (leaf 0xce595242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6585b)) (.fork (leaf 0x18624c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x101147) (leaf 0x2023f4768dd)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xad645f8bf711790aa63f3829081f32c8c595871b111a03e412a42a1906a2b144fc429f84ee2ca214ecbd916561b0409c88631056222a14dc259032509ce1398b288533243409c429782be155a14ac29107fe18844d586628527218c414888a8523265c3178662851f04f412a883d11890a36592810d09ae0602143c1550ef61afc35b428596520a240ea827885072c9436b873a84fb071c13e4267879a0f2409d4263879614e41de426194e229cc0cac1951649097e5758ac314c62c0212ec8c117e6231212dcb3115663004557425993ba277c09c425591a2232c09e423395c22cc2117cb2b0b522344447422d88761432114c44d044f1504280422386be0d8409b42218dae277c35b4215964a1d145ee873e84232e2c3cb420f8a861402105c349068a04da104d0032025060e0c18e36840b060c71a4203830638ca100c1831c6107f60c18e2e82c7058c6a141fb82c635020fcc1631a7d07ce0b18d3c83e3058c69d416982d234d20f7c1691a6507b60b48d3083d705a469741e782d234b20b6c16d1a2507960b68d10838b05b468741c382da34320e0c16d1a1506fe0058d02837b05ec65941bb82f632c20dcc17b195d06de0bd8cac836b05bc65241b3814a323a0d2c0a5191905d60ba8c7c834705d463d417782ee31ba0bec17718d905ae62f817d02d631420d0c17d1899067e58f82fc833b2c6c1714099963e0262029cb1f00a5064e57088491451064631c8af70fb1063e1aa8136831b1b543a1418b8d3a1a7c59e4189906228ec4fe4187906228ec430405780ae04da0c2ce4f109639420c1ce2b000238b20c0c1911649044658f810f022105e65918723177a1c820b9cc85190e02220b8cc95192e025e04b8b2682db341c0aa8d0882d334a4695810f8db22c940878b2682cf35146a3816582962c8c37b8b2482c734dc0ac8d38814f33d46798b631999002e0058ce119e1002e0c080a702f632d40b78ca702f2324c0ba8c8302ce05940b4816d02e2058c0059011201e304a005c00b1841058e0b18c2e82e305c461c416d82da311a0b4c16918ad05960b28c6682cf05cc63a40a782f605bc052817502ee33246658cb91966328c6528c97191e31f4637818302d6059c6278c51189630fc0538c3c8307317c33d8c5a830305ec0b780a519ba337c666817f198a32cc6528c8d190a2d5c643417f999a32dc5b08cb882fb05f461d813f187905f60b38c3e82f732a40ab8caa82df02940bc8c90814b05ec0be816f02d6059c6308c6318b6313c6288c4b187e029461e417d82ee31c20bdc17518fd05e60bc817702e631ca0bcc175190105de634800318d505d663b814118f105ce0b2816f18c905960b4816518a905a60b68169188905b60b8816d186d05c60b88173201e403460841738016307a0b8c163185905be0b2816b18a505960b48165188505a60b68169186905b60b6816f201a402c607416f801630720b6c163185505ae0b28167188105960b48165186505a60b4816b20164024606416b8016306a0b4c1631851059e0b28c3102ce05a48039005181105a60058c1682cf058c612416582ca059c80490071815059e0058c1882cb309c0b1cb1f1845002e58d8c14801300245dd800a82c300245dc800a82bf00245db800a82bb00245da800a82b700245d4800a800f00245c7800a800b00145a6800682b300145a5800682af00145a48006800700145a38006800300045a2800282ab00045a18002828300045a08002827f000459f8002827b2c8458e8b3882772c7c58d8b3682732c745908b34826f2c6c58f8b32826b002c58c80088267002c58b800882632bfc005412f9396002a096c85f000d04ae42e800682532164003412790ae001a092c855000d048e429800682432144003411f909e001a08ec84d000d046e41080028233207c0014117903a000a08ac81b000503fe40c800281fb1bac00340f98dd2001a07bc6e7000d03ce372800681e31b8c00340eb8dba001a074c6db000d039e359800281cb1ac400140e38d56000a070c61b000d037e30c800681bb185c00340db8c2a001a06cc611000d035e306800681ab182c00340d38c12001a068c5e70005033e2f18002819b178400140cb8bb6000a064c5d7000d03162ea80068187174c00340b78b9a001a057c5c9000d02b62e280068157166400140a98b2e000a053c591000502962c780028147001c2c680048143001c2c58004813f001c2c48004813b001c2c380048123001c2c28004811f001c2c18004811b000c2c080008117000c2bf8000810f000c2be80008103000c2bd800080ff000c2bc800080ef000c2bb800080eb159c00440738aca0022037c561001101b6277800880d713b4004406989d20022033c30300090196180800480c70b3c0004061859a000202fc2c500010176091800480b7047c0024059822e001202bc0e9000101260738000808f0284002404580da0002021c06b000101060338000807f018c002403d80c2001201cc05f000900ce02e80048063016c002402f80660002016c031000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2bdc3e9439590ca0e1e19d83fa801b271c0064307860e3f9a1c2c3071fc90b9e173837c86ef28e451b8b3c855f20241578b2886b3188c33242778de21b5c143422b95e22c220f4cadd15ae2cf2006c00d012e009c014801c82e3142c5c28500803300643434113965604a4095888882232ca413b8b8304e5026e3f386210cc90266595811d023e222200ec30306be2ca44068b27038e09ca00ccbc30d1100362148b2f07520ec40b88b31001a11342808b850a1500360018b2b03d20e7c1d48171166200ec012802b164a009c1a780291646297c185883106b20ec4115813d012e00e400e801b001e00341c2838316520b2415382af060a0d6c04c82e901360c3c00c81130222065c2708377145d0e161d48171004a00a41d8803903360dfa1c1cb2316561f9c404830506b60ba41878377145e0e0645788a311190dfe5988b270a3e08d42834377966211642808b850a1508ae59885fb0a3e0dda0b8cb2b1646297c0b8802500562c94013803706b200e401d802906fe2cac1d4834f164a025c59187e70c42202433282e90456135c0cb8239164d08ae59583a9069e0c3c59187e7164a037c182835b164e0d8c11c822a86ff2ca41538b2686fb1f9c310837b0cca03643498695027a2cf441f8ad7148a28ca1b4c6450c9e1a1a199c439095908ae270819681bf2cac1a7830f01b2000c00f8255027a037c0c34171804a00ac01e83af164a0ed47708e4f07520e7c1d880391afa354c0148d45006633cc0df816d006e33340138cb702e606940da81bd198a336462c816b02ee05d46458ca10376330466a8cef19fe0794693816902c635446b2803b1896068462e817d0346322464e81b9197a33446758cfd038a34940f781fb1a9e35846bd8d8f19c2339467c81c31a4207b40fc8d4d1aba35e46c58da702e232640db8cbb199e338c67b81c11a3a07ac0f98d4b1ab235d46c38da31b7635ac6b78d831b3e36dc6e88359012e07a4751801d003604fc007800d1c1e066c0ca831f00e6135c26784e11d1e0ccc7dd8ffb16560d3c5918d450fce188433280d90d261a5470f8f3f14be3e6459187e71c0218847d98f75021e2cac1a78eb91dea3f6404b8e791cd6007c72e800306160d9409e835b06c621141808d951b3236cc6e68de7061e0ba45938dbf0456371c6e98de31bba37f46fc8e0d1c16386c70c8e291c4e060c1028e4d1cb639a473b8e8b1d3e3ad476383710df21ef409c8de90bea03347668edd1de23c1c1b48fc50a3e0dda1b4cb230fce380475c8e6b1be6382470b8e25040639241b48e591d8a399c7588e751d0e3a6a1b4cdd316461f9c1ad8f891e620d3c7908ecd1db23bb47818f1d1e5a3cec7a486c9060e2c8c3f38e011e620d3c7908eb91fd20b846a98e6b1a2e1c7468c86f90f76079c09c81f10be635246d48d571b5a35b46e18d811bb2365c6f78dab1c0a370470a8dd71c4637b41008e031c8a384c72b8e211cca07f47398e411d06395474b8e631d5a39c47618e7f1daa3a4c7748ea91dfe3afc78c8ed11e563b9479c8efb1e8e3c547af8f291e6e3d147ad8f731f063e4c7d18faf1f723f0c7e683671fae3f7c7f38fef06da0c1c7f48f0b07fa3c3c2068f251fe63cd47fc8f4320023d5c1048f6f1ffe3dfc7fb8f8f1fda3e7c1b48fe4866709cc11a833301310dee5798add100e2c22173c37b167a0b9c5238a3086f70d8c5148a4715ba2cf21bbc83707190dc6591871f01e21c721b6c86513190da67d68fdd1f6e3f547e08fc886cf3f442988fd2861f0c3c595435b86b62c8a1b2c83f02520d8e5158c07145d0d8632386510d0d0c161828b2286bf271c2e082e886bb18742f5435b81fa03dc38d435980560ea45918b2b006e00ec0148027069a2ca41a782bd0ffa09d413b8231164d0d3e4d5899707f90d3615482db13560ff21a1c2b705b60b2415e43398a3e073428343378c5e2194332888d01b20952199c1110136139c0894331863e2cba195c38f17220e42191c13d04aa218c412888e86432c8c3a486b90e490c7e59284df03290c767c384991f110c5653c84ac861f226c454888c861b0734286430b9656222c5fb88888613259c59e43079fc2057c7f1430581d203ac38d43038b820b8a180c7810efe04e217ec25915550b9e56b8a0b058a2cf452c876514fd0b2e48482ca85bf1f445f487d683d300dc0448b23165600ec014802703d2265c15482bd16521ff413a81c7164d07a64e3809716462cac01b803b005200ac01381e90b820b8c173880d05d107a60148027006e00ec0158b2b164607a4592808905be2ca41538b2685d72cac4678a5911190ba63408bd10d050b9e594808904ee1ff415e89ab07520ff2171c8030c421a02170cfa714ca3ea216fc2db13560ea41fe41e9811207a415482d705b71f9c310866285af26ac168cba307f90b3e3148662859b2ca40ef8272856f265c15b42c181c61c7214ac2bb05821f9c14a42cb920e04e20cdc19b16490b2659487fd03aa09d2079c0dd01e604f2163c73b17be1cf2162c8cd119e2cf2149c29316550b0e4ed84ae85832ca413b82bf8ffa0af63318bd10cc10aee4d5899707fd07a6594827303d209da13ecb290ffa09f215ccb231656049c35f86c7027204f443588251115049e591871d17be1c6a06fcb2b01be095409e812711110ade4d5834707f9095e6e982571ba9)) (q (ReplayFast.packedGroup 6 0x19ec3354075895a2cba01ecae104b228b2019cfbb02ba3ef200ec02700522c8c0d98033007600ac09f803d16462cac00185c1138e00745918b2b14be2cac59189c70b82200c31080cd0de60dc403a401d803a299459784b114f20ca415a883f108a06d406980de836b04f40da80cb01bd06d609c86f10641007659181270d922cac00e8074807b2c8c0148027007a2ca40da87fd00e609f20dac027165600dc01d802b057a2e8c1a741b38fce1ff413e80731651037e1af880d022100764e380d3003901d64e385c114e201d2066c0d301b21a3203ac13d107e109415a4073970e09d201ecb23165600dc01d802b004e2e8c1a64033801a00f47518037006600e401d802900560094013813f070a0ea459283ab16462c9411c82bf138e2cac00f8e5d000618840398b6d054e0acc152819705be29cc19486f9165e133c03a80d30196096409c8863108a22f4463867104aa026c441839480eb2c8c3108b2f138e01d41bd8b2b00061a1c1b086810d261a545d1841f019a29645318a65167a07a4257815f13c22cec1be8a47146621141808397081a0ff2066cba301b2000c1c380de80e72c8c5928239057e271c6be8d531a8a33cc0df816d196e31640b5817702ea06cc0da81bd198a333466c8173191632840dd8cc119aa33bc67f81e51a4e05a40b18d511aca312c0d08c5d02fa068c6448c9d037232f46688ceb19fa071469281ef03f6353c6b08d7b1b1e325464c81b71976333c6738cf9038634840f681f91a9a35746bc8d8b1b4e35ac6b98d871b4636ec595819b032a0984087807306520b2404d80d90d26387c170830b07320d9415a813d108a0dc41ad8b2f0df204e40658ba3019a147c0e685430a1a2ecc2208a31150a0b9a066cb23164a08e415f8b2b138e065419482610336043c1cc82b5108a0c2c1b2813d06e21be409c80cd00e6383c3108d6b1aa635f46a28ba3083e33846718cf7038234740f581f31a9635646b78d831b3e36dc6e882e90f760db47358f0b07fa08f475c8b2b1e423a3c7fd8fb3030a3dd47008f31164639e4185836907320d9476682e9056a04f42068849109621141b8835b1fe636fc770826306022cbc7cc86f90f7a1eec6e58d95099e04e46f48de71b323eec59d85f3019a37ec6d982571b5238346e38de106ce36b470d8ddd1bee370c7148df31c1637640c18e091c3237bc70b8e271c0a38941028e15040639347118e491cb6080472c8e691c8a399c73b8e571cea3a2c7328e871d3e39cc74d8eb51d063ac47638e971d8a3b747568ed91de23b0c7768ed51e123ba478d8f051e5a3c5c79d8f2b1e923ce47a38f5f139e3d345188f590a963dcc7ec82d687572ca4153811087532cc41a3854307050e160138029006e2c8c5928239165600ec01582bd17460d3a166cb29054e0b321c1c33916610dfe77a83cf1ded0b9e36489fe85c329645318a65165e12bc26789e105cd0b5e7c182e08593265c16b42bf964a04340cb84d7165d08e63f38b29054e09f211ac7e7059100365938235004e0034015802916562c8c01b803b0472297c15f4337955e2fa455a42bf857e2ca404b81110b820cdc15582e8866f26ec14a42bf96560aec59187e70de60dc419b829587fe2e7c1fd4239804e00ac014803700762cac591800d052a0aec11c82bf164d0b0e7638edc857f2ca411882bf04e908f679e815b1e7d08ee7ee83848473009c015803700762cac591800d05760b6a11acb2f004a00ac00682c3166200dc01c803b0052009c1d4823516562c8c5988a5f05762c9404d80d907562194446825504720abc0cd8b27047a0d1c1bf423996462cac52f8865111a26ec04b83c505d20c3c4518b2716461f9c04b8b31164a08c411d8239032e135c1ca838308b20eb21e2cb310336147c1a38b271662073411e8506846b08d4593438187022caa1dbc9bb07630d4c1fd43af889a14021d6cba10a1103e6220850281e72cac44688cb01e603e208ac845022a28ba1d5c34707f50da659187e706162cac149882f0bf617d41b443a996560d0c59142e19f8a3fac5958b2305c20c2c1ad8f891f263e8c7d78fb91f863f347eb8fdf060e3fbc7fc900104123ffc7fb8fed070a3f747ea8fc91f823edc7d68f9f1f1e3dfc7b68f6113e6278c556439586b60c145174387860a0e62161c13f0006009c012802b005200dc01d8039001a2c945918b2b05860abc14a8b25055e044418f8b2e8587009c015800d058626ec1fd833a863f2c941578195099e137418f819b16de09840878b2b05762c8c3f3809b01b219e433a82b5108a20fc09e838716560aec04d86790c421be43dd8139019a0cec1b683fa870f0ea41b84369827204f437c837085870b0c597423596522c94153819b046a09ca161c037027e000c0138025005600a401d8039001a025c1748369164e2cac15d8b2516460a9c15882391652065c3f382db0136135c26f84cf09c20364349869506f60b0c1ca8a5914c629940f48b3d095e276c1be8a47146621141808397070d0da604b82e916560aec5928b23052a066c0ca8369021e2dbc26e84cf09c22c9c11a8273013603641d48398872b2cac182830f04aa0e5446342c396460b6c04d80d90fce2cac1cc8a5914c6299416182e6875329645318a6505860b9e04d86950d260dec173439986160c3c1b2836306b604f21cbcb290c5e) (q (ReplayFast.packedGroup 6 0x35320bec17d03e607ac0e18d1a82fb059c6a54173836e10740b981a302fa068422344f79f6229cc7d940f381ba03ca076c155028a041c07644f3800221bc422882288172c943a4840a844f2ca4401822689e3271c4bc840088270004209441196461d3420843db82820f6a11cc15504710e0e0a0809500e10db60a0836c86cb0e0c598435f964e040c1b2434d946e28e41af834c864305540a1810901d900ae313832080130024015403980722c921dbc9c7076d0dee004837a830f00140c3422182aa0882114c229166113be3328bcb0cd503960728b2284ef277c13b42df85be2ca2058c157016113b62848b3089d7140459844e98a162cc2003c007102d139e3a18b2489c30004411415f82be2ba226cc00510c1134e3e98b2889a31f3c59442d380020b4a265c0030bb1056e0ad89cc898b224c59544c391222caa260c15501d910de0ad8436897b056437744b7828201c201ac13f006912d625a8b2e895f12bc59744b189622cba259c1550d6d090e1218b26848b0914593424184822c9a123c247164d12b625b8b2e89571c8459144a98e362c8a253c8891655128e38e8b228943222c595449b82c22c0224cc88f1655124e5578b3089232acc598448f95562cc2246c7d51651122655a8b30890b2ac45984483955a2cc2240c503166109e613c8b2884f709ec594447f828217aa23ec7d7165111ee3e88b2888f31f3459441c5801215a20bbc1c502ee33f4679869719e905de670817688db2ca43e78be30fa50aee59487e705750c5e1888317026d026e2d5809a88d735f43a88d7e88d326ec43288c488cf111409b418d964a1d240c64461896a2cba223c44718b905de0bb8ce8885310a47eb445f88523f520b9c1731911107620e8c9888bb1cf4592445b911a2caa22cc0bd03a6106210fc21b16d6087a20cc14106921062229cef512c23bda225ce1102de383a224cde31b7e371a210cea311a63a92155c3fb16be1012113c6390f99079614c834b080106660cc8b24837f2b0c55e8b3c83770cec20041a5844e2cc20bfc549047d05ee593824b048d05c62048421080905be4048b2905562c9a0b6c171166105a609f859a82c71b3c59140a587960f1c59d400b83ca11240b1816902ea349c0b681bb034a002c052816f02f6340c682817f037e32e467a8643190d06fe6468ca5037e32e467a866f192d06fe6598c9f1962331c66c8ce119d906960d28cc1037e029c66a41bb837e029c0dd8cd919de002c682444982ce35420f2cd651aa506e60b38d4e82eb07940dc817719de05d40dd8cda837334040bb8ce119d105de0ba8cd719aa05fc0b58cbc82eb05ac0d28cc282d706e4224844b02ea05dc223816a889705cc6454449883a326a223cc590b86316a21ace1d000e387a219ce5d000a397a218ce6b165621a4736442f9e5e271c798442b96563ea45308fa688533f4c1d48fd088473fcc0b08ff4837b3fec0048ffc8377069466381bd083a05bc65141a58376108c0b981a48847107464f4167964635140b38b290dfa351a11fc23f164d107664a8097192d106e74e8eb11d663a8c7528e9717363a3a20cc07d00e1105e59585ab132e0c2a20acb2b132e2cac2d5886b1115104e17a831105a510462d2872488171b543a044039342266c59e43e9918e230409185b702790f7646a83dc87cb17e43cb43dd91b204f21edc8fd0bea17aa1ecc10f012e08fa064cb250e7e0f5c064813c87af2c9419880eb0e7d0d465988aab17fa2aca0c7c351031d09261248b2687ab141c59843d38c72200c34043d18772019c1df43c58e3e2c8a0b2c1650dfa2ca21d5cb2501d203c439e43a99592148459843978d0a03541c3c69102790e160e481cb026d0e0e56289cf15690df6085823e86db072c038436988ae115409b40d58d0a035434043678a3611042864365849a091a1b0c24f02750d7e35286a716790d3651e8a39146e28ec09e86a10d462cf2199cf87147e3e22198c73b16490c8e59784b5173212ba186c54306190c862fa8662863f1db43b48b3c857f1dac3b88b3c80b3016409d4299921e0a6215dcb290df21dfc3e742b390d604e2157cfd90a963f6a115cb290fce08aa130c7e70f9d08ae59486f30c42200c16f419796da065a065c83f06c600ee5208a45167900de1918b2a801b00345938b31068e150c1c1400d801a2c9a00ec2551119003600e800c805726f411540299b063662013cdd304a6375200ec0370076009c00e802b16560aec0148b230366297c09382950d920aca01cc6f1050500360068b2314be2caa012c6930d2a07a2006c0390052009c01280370076003409f802b0006007419080cb164d08de4dd898c81972c8c0d9837116560aec15e8b25061620ac11b80cb02721be459482a7022108de59582bb164a2c8c0d982bd052a26ec15f8237013e0cca11bc2e906760abc0cd833104c20ad44258849077208dc139831f165d0cce1c083868643009c00e802b006e2c8c01d8029164e06cc59582bb05660a52173cb290de61f5a170cb2f089a135403a42d794ea06d2164c84914e20ad2160cb2f089a135c03a42b396562194311888d0cca1a3c12a401d803a2c9a13ecb230e921bc435c872084eb09d45944263945a2fcc51840e581ca0b0212bc6f904731b0435b422b901608aa0dacb2f095a2eac25840df965e135419940cd8ce2) (ReplayFast.packedGroup 6 0x3dea32cc1a10371195e28e850c8cab20a427041db83b6077409b465383a2074c09b464f9c7220dc71d464d906a280a324c6b90965191e4e385b704b9138e5e084c2855b0ab427181c48c8b059459146439dda3c0a31fcb2f0626176a30ec14904e5186e12a813d107a231a30cc40f07f9185e41884988c2b3dfc7c746138a6214ac1838533034208ec0dc4611855a2cea307c401172e0ff2306c6f10dea04e2305cdb11b8d182659784d70bb918062e082c88beb17cc23f40f793f203dc50045f18d162f3c34245eb8b4e1a4433445e98d1e181434345e7966207542f2c51f0901176e2ed8b2e8bc72cac2d58a5f09411786303847e8bbf268c2d585ff0fea198a2eecb2f029201d22edc14909be01d22e4c7e70b91176646e88db1679175e34785f90ccd17562be85888ba716bc1dc45d189d6173e2a18b268b9b02d405c81368b9729cc25840b793fe15f405b80c30951090e1218b6d0489078e0f181e10ae5172637987d885bb0b741e483928b8f1e042cb859506011716598854302d916e65988543067111e623c8be109a516862d081688b672c9c1268103032d16c638086ff027112b62568b250e0612ba2d7c0970d0116763ff880706ed166e06a8685018a15f22ccc2a704fd032645e88c1023e03222cbc6fb0df204e22cac5a302d1164e08484c080f30d5405a80788b232c9c1278093048505660ac82668b1f035c06e86868b1b1be411c458b827a095441f88c68b1328044ff88310d9604f22c3c9ff025227e22c2c9d113a604e223ec82b09c106b60a48b230fc2059423e41a7834e06b4133458383b603b22c0c2890176071c13f457f826e0e14076457d947628f409e426182922c8c0b28260832f2c9c1238b5b049106565928197032912b62578b7b0959119e221846686730ce4598457b85b20b4a2bcc7ff0fb6134a2bbc10709810db6042838a80f3025403c836c8aeb18c423f457386320c6c09b457193ae276409c456f93ae156642184e08237266459541178236045c514425f9e060dfa0b0c99502c21fdc12f441d9f161072291cf651ef914867b28f7684033d4479282008a333bec787451783d63baa28aced11dd5144e7688ee48a233aa475f450f9cfe3a4a21ace7f1d3110c621a84308a1737646f745099bb237d2283c1e71b8514166d68dc28a0736b46e441c183823662059c0b31ae914066ac8d74899302cc6b7444b9ab235ba219c42f0a463de2217c42f086614847a9442f885e3d9a219c4330402146479344338856145c788442b83fa145477e41fd83d6144c77341eb83d6144476941eb8346143c76041a3830a112c7554185830a10cc74a4185830a068c0f581fd1c8106160c28e80834710a40d1850b1c0d10a621185091be1108e0f885071bb507c60f385051b89079e0f385031b5d079e0e085011b3507060b381f11b09059e05981e71ae102ce0e081671ab501c60a080b300f60774038435d921217cc0a0877d0c0e0d7212bc15513b21dfc12b42e58ab213220f7c55905c905ae0b581ee82fb05ac672817d085633ea0e0c16b0382108c6734033806610a229ac0330a6914c629885348adb3e147ca456b9f063e522b4cf851f25159e7c18f928acb3d747b945639eba3dc22b0cf1b0409157e7798f088abb3bcc783455b9de23c1a2abcec71dbd155674f8eb48aa73a8475a45519d423ada2a7c1f91d15060e6fd81828a9b37f40c145459b9e379229ecdd11bcd07ee6d28db88017002c6c841ef99ca07020b5c1ef02d632fa0f7ccbb19a506f67f581bc83733fa40de41a19fd23fba0bac1751af1002e0ba800b1af505de0d08d5c82eb14f40dc81fb03de05dc0ba8d248a7b06846b145378342357a0decfed03790c1e7ef830688533f3c21445359f9a10a222fcfcb08bd14ce7e4845e80673e9401945319f4600ca223cfa1088d14ae7cf8446883b3e7420e45299f361072291cf63085f14847a742059e5a0812101cf2b040508f6794823d085e3cda11ec23d1e89148628c85211e4610bc7994521847a3d0228ccf0d0a2f3be428acee30a273b3c288cebd0a1f3a9c225ce910867061473e41f99c9607e20f9ce4703e507b672181ec886338fc0f5418583fa10c42198e3d030a394a219c4331cc110c62188e6e830738340c141c39c16070a0dbce09036d10d670281a283fb142c0fe84351c06112c7094435886a3882285cded0a13375c283cdc10a0b36ac281cd970a0336040f8cd6d03cf059c6ab41c199f205f20b3c42b02ce07c40f38d1919ee07020b3c1671a9110ae67184239976333a0b9cc4b02e508266248172837b08240de84231ff106f60de90008413082421584231fed10ae0de8ffe806700cc7dc842b1f5d00ce0198fc2888f111c7db842b1f59111e0198fc0883b10747da842b1f5510760198fbe840b08142178f3a840b08f47a44203840610bc79c4203847a3d1a100c201085e3cd2100c23d1e8507e60fc8201030a396a100c4331cd107e62188e7683e707cc0fc81851cb107e62198e6683e710c473a41ed83da07cc0c28e5683e710cc73241ed886239ca0f5c1eb03da061472a41ed8866398a0f5c4311ce1060e0c181eb0896386a0f5c4351c51070e10281c3089638620e1c4351c4d06de10181b70896385a0dbc4351c49068e10081a3089638520d1c4351c4506860d081f902ee347c0f641a182ce)))) (q (q (ReplayFast.packedGroup 6 0x36fc6e547a386d213aa2e9cac713f116764c888f51319166e33280d90cc500e65928a7100710c8607a83208a4f029459d8527071915962ce859a863f16dc18f45638a86174a102c2050ac907b61028562836f06dc0f6471782ea36322b2c7170ac907e638b8f6e83e707cc32781f91d191e7e0f98e888e3307cc743423d847a1c62101cf1904051cfe05e87a28e6b1ff4591431781221e7a17ac317026e119c17a4703851202ec0a485988deb23d439f436d8a5e0db235ac6f50d691bde04886f68c8f218c3814109828a04222fbc4250c8d174631087ff0d261a12256c4ad165d15e63bb8b310ef217422bac579165115be483856e887b1dd42fb8574862310f417c857a85ef0c4417b4593921a1cd2209c443067a0b64209435588a2164a0eec1dd017a0d541c1447988f22ca23e6c3a915160f52362c6c51afd140629b85008d5b0cec35647c795c212223e0cb230b56297c09347b7889e114409b47b58eee120a3d8c4cd09b61ea239fcaf70e7d130e2d384c28f5f0da41694679966223bc570867885ef113c17b47ad9e2e080a3d5c5c106611ea6145828116751e962d584a08f4702fc09b479f8afa1b2c4fd4799947621045164795824604f23c7c8350bc515862b08562833b1d440ce478d9dfe1e2e38c8f130479090e1218b268cd3199c5de86688cef1d3433b478988422caa28ccea317363a92100c51904010ace43682b28f0f26ec3c2c5c111811e0e4dd86808ef721a4595476d9b8e377236ecb230b561b721b0c0bd0ae5093612683608ec30d1c28f850c8ebf1b244fc475d867e150c1b3475b939e15f451842f585ea0cf42bd459f8fea1d621b2cae106c905a62df86f50b3e05a23acc9970b5619921becb270a920df2279c4f302711d5e7818f8f1e2e3dfc10187538e2e3db23a0c7e514b6126a2c9c1450b25190659486410e811d4641b8b2a8e970e4c5aa838c8e83020403b874116511d1e5198bdd14591d1656289cf0e791d0e3f38b228e831f842cb84d08e7f1ddc5658ab68e7b27ec5ec8a008e77211c270473593ae21ac23e473394e2064a357c1390ae21aba154c5ab05511cc64e78ae1156d1cbe4e78ae105962ada396ce8f1d5a3abc2108e7b0a1d1ca659881df041d1c9634d833b08091c8e19d80bb084a1ac21c3c68f070d1c862e0868481f32cc428d80f88e3f3384053471d8416186235cc6350df616f42ca4699964a29c4141869905690e2635c83888ddb0214376852f0d732e741c546138a3e0e2a2d6c99f13522cf227bc4f70c2510ce35c85ad02e6193c10484328ac31ae42b042018b5a1ae4100441d89ee1072294c4f70a5110be10485ad0d7205cc327842f1ef908f635c823c8a6f082429b44318c9e10c20f6c64f03d9108e1048173084637d20f9c64f03e5153e327854e82ef08240bb40b382e608240594175841205d20f5c1730c9e08240f58ee4830b082432781730309141e10481730a0d07c6104817303e107f60b9864f041207f20d1c1730412193c0d18ebe899305cc10484c8885308240b984288e3705cc10484231bdd070610481730381059e104817302cd029e1048173014d079e104817303ce37220fdc00b03f5145e104864f02e6145a298c4f70a6100ce27b80328a6b13dc29a444789ee111a295c4f70a5515962d685648ac716b42b142038d72080a102c6b91e3a081238cc5ad1ea91c5e2d68f588c4f189c31581388e2b26a424d4713821613020a3c143028e04da388c10d048d1c3e0b28b228e1b05440a981368e17009c6f046f7813a16d41cb4411964610442d2874d0ded1c2609e857d107e28ba383ca7300e91c0e42286548dfb23ec47e81388213135c08481808cf32b1433c46f797b20f12378cb2f09be053403a46ef8b8229c445e46ed810a14bc1c441bb881e06ea375c40f06550e761ce839f047d1ba667a869719e51b9e65b8625197105ae766837f02d51b962be89cf04c51b8e4e7857d13fd1b865948149054e09ea36fc83302791b763fa84a28db705cc1048167005207042358d6a8db32c9415386d1821a066223dcb2908f6123431a83008d9f3a5c73c8e828d8b35f43b58b22837b0c1c299823b03791aee131884906ee29b451443ff90c6219c09c42d185a20ffa35bc42506760ee2005c2091aa61adc00545ad9e9627547a642099a2a058c68b4173965605cc2d682088c9f193c59546b99e421a6c78f41bd9fe206f235bc17702e91ad631b85bb0b2901362358d54806b02ec30c400d809a003401a46b3904a20ec2704123824628c2358c40f080d1abe41589f88d5b0bec21283c28d5718cc31b81388bd71a442d385eb17921992354c6930d2a2cf2353c0890bfe0caa352c13d0b6e0e5a025c00d009600d2351c4d709711a863fa85ab05791a7e5918a5f0d9a049a34ec6930fe219aa092c45b024a128217bc2f705a51a6e4d58b2a858f0b1c5924699908a04e222ecb250e921b5422e431f938a062c4d9831f0995048e0918a288cff0c4c33ec4250555185e59582550c2e04f233dcb2b04aa04f441884c48cf3273c24944e389c6131230ecb29054e187233bc74902790c767c78f91063a3dd47bd46739ef63e32337cd7d036235fa0bec46b1ad6112a0b5ced51dd23bfa053c16b014e05f232fce831d2d19766be87671afd0f7e77a83df1ded139e59286d5146203f4273465b9ed2) (ReplayFast.packedGroup 6 0x35412a40e38fda04f42be818901c620e23f6ca3d0da620e238dc34d02b60dda218c71b086102c604180b08fbf1fb43ef8376848f08fc023824691d3377428448e79b7e04a2472c163042d16d604e85b48847001412641b7884606da01dc03b14651a2e1c3868b072d238e2ad8eed0ac23c0c470c7ad0c2b3dd47b083330c2900a6014850291bf16ec19848dd9ef63e3c7c686598a5614a432c48919d5e224246dc2550f0d236620f8b3a8a17142c2184775947620fc519456d9662077c3ba41bd9efe15b419981bc91af07e47bf450b88be142a46ac8450ddd1cb652186a88a33224428c872c91a73a5c46143c3964e009c6ee416d966214fc0b642a5867602941e1417b964e0a940bd48c99bee070a41dcd871119063e0c7883a91873ab4448418b831615f20ecc5b7117d075e0eb81d9026d23065c0824089ef3ac42ad888b0ac23b642b38eed09ed0f460148db2833f0eec03083d10772212c0cf445f8052141211dc45f047522e604a8458916f3a1474b47579d5a224476a44f78eae13da45acee90f191e566f981b6837b3e3c29581bc885310a421844e789ce1e5230ac5670ea6185427b48b390960ee2458c5a708b512ae3a486c9095522be76b8ee906fe3bfa21ec60708791446287851091572cc41a3884e914f08ec20e845e80732c942e08038914b03d426045d99d461764752420f86a6083a416c2a3050209ea3a6c38709dd1696591874d0b4a0f122acc82d0ab1228e59481c70dc11966019845f0cb11a9604e86a4844b0894260489f8122027c36586e2844b089410e48979006068a2dac3870dee16d4345cbcf0d1505b61a9816c8bcb2cc41a385e4912b055c09e4893831e0fea439c6671655207e12a881e9067230c5e288c6901316f42d047eb84020dfa32cc3070476196238bcf751ef62022299c53304751b9e260873e855f0abc41941738fd621cc37381728db721cc37386da89ef0abc27b443390e61b9c3f58717086510be3f588730dce1c5c21745118fd61442211c6e710e6108a2abc7eb0aad0b0e3f582c281671b9c05941eb8fd61b9c439871703d5141e37388730a0d07c6373887303e107f63f588730dce1c5c0fe44c98dce1322214c6e710e610a238dc6e710e61c6a0e0c6e710e60702053c6e7014d00a6439802883cf21cc37381e683f721cc0fd400b90e6002c6d28dba8a2f1fac43986e70e2e145a183c2af060d08ee157823a91231fac761488f90e63682446c8731b39222e3f58ec49113212451944e9966213a45c484808523198c148863b07f5221e31083870cd9221636a8a3d1071040608084c0834718844e085e90d49061643987eb0dce06142888449034506f61578535037921fe0138dbc8193170406a80c890f721cc3738d530381142628481b68f6b2cc456387b490ef03d440c472193761c82216c42d038911d6593810d032d11c623884750715112628c8e8e855f0abc59341a99b9a11220d3c1a703520292333c667177e19aa439cd93039e3652385cb271b7e372c38548719662146c1a38480839f073c59340f996620d1c07c486f938e0aaa3bacb310eea13aa436c4db0495195e2a1865690d30cec2dc48618ea63dfa42fc86f10e204e242ec2670719216e51d8a0090b31aa43f987588c5b142c2184071812a0d0403841698c5a21c40b448578a2608021e0ca3b0e7904b61e08b5b0785047e08f812b0e8d0486090812d0e8d215640684b090a703d4076480f932e1a6c20241678dce338437481668e3f1b9c38f41299b66371c407411d823a04a43a348518e323a6a427c51b088203e45c484e8909b028404e883f0afa1d1a423c543067e0ce241dc137012a0ee232bc44106a6195a3bacbad07a91dce3b9877502711ad643686b4907328bc5fa8a308c9f18f44cb89bb131912260db8ddd1be510ae02e813a87770ee45ce83ba847b1224247420982d61e2a0b9c717047a0824327817308563c520dbc717036d10c638b843083871c5c0e1454d8e2e15320c1c7170305061638b818483471c5c0d1448997ce122241bcab90d510bb6311899713190b4e19e82ed05a520ce7ba81f91efe15b427b882986663e3a413cb29054e09ca412c9bb019101160218045047d208e08684949043170c2dd8180903f09742db858a903b0c4c26f81b490372cc457b8901091d147628e853f06a6075428648198a5e085a40bc3a9158e085a40ac5bb0c55204e6be876f1afd204659285c110060f5a407c0271bb920365308b2a901728a46018a2a90130ccc7c64805800a04f2400c21d04321cd404486628473276411c424b84a2092c59d47fd9652052c16647f7964a0a9c0a4828c8e2f380439a8dfe82eb1c5c0ba87ef1ae505d60ba8d8a8fdf35f46bf8d6b16fe35a23f5cebb06ae3ae2315c62b0b411f961a386188fbb1b3441a87db93ee300c4fc47d987522b141c740e794e601d2068c0d101ce04e23bcc1c908a21c4a033c16f04fe071c593406580ca019c1c842ef85de0b4a1d7c7770ef22c9c5988541068e0eba3ebc9fb17da27fa3eac6310c6a04e214fc14904fd01ce5948073053d16660e385988fa718843ec44539dfe3c042298ee10a250c264b183088fa3021410b47cf96520a2405d82748e8b2cac41585e28dbf2b142be86e30e8a1b2436f41af889e114439f41a9835206bc133439387222d641c9453d8a7a)) (q (ReplayFast.packedGroup 6 0x117459148259376209414186ab01a90ee60c783b902aa1aac2d749ab83b609cc386809508b122ce597831b044e2cac18983ef07ea1dec59887290a860da404a89bb0c0222cc377422787ea089c2dc491b8ae608de04a8418844f273c595877b044e2434337422796522bdc11b890f1236089a11bcb290ef62bdc5958997046d246e595877b12360c0202bc29905d900be031802f00ad222e4328b2a8cd3273c56385d48937222c595426b94ba2afc24d42658d1e19a2112c26504d6089241bcabf106d269e04287e891cb2194595442b833225ec215449b8ff6126a1b9c75106e623944fc40d38d1e034c34444d19652165c26847a3817a1e8a4ccc38713310e9e2b987e4874b0e1c2774241874a0e9c12049a58e6a228a4d0c8d1099526763a8838a9337150448849999286251c34449938f5e12424c8c387027a181434449898eee2b1c24846a3829206bc35149858ae60d3a4c1c361017a02fc39f84670af5260659186bf0db925fe207807b07150bbe2f5813c85ab0b541774499977e12620d8c13b036205e24becb250292137c15381948fd3147c1a3838a832b06540cc804f0fd10e463a8839092f7066401881808107020c1e6838e82fb05f459145878d9a2b1c2c3464196522bdc3bb864109a125e63bb8ac709251ebe3d7813692ef297c59549758d9a2b1c4ff456d96620d4c2b6497386fe3c0a335c80d095d13661d48ac709d1047608e84d889df13bc335866501121a6c1c54143838e050c07a857691b7219446d47d18512147c0ea87d092e31ad413b81389017265c2f544b38df212ca290ca71101508863bf8220883b148420e496f82521e524b6c089010a0aa24b5cf010f1525363a8839280b31d4416c894d13f100fe01f8058865f0cbc125415f84a6057a2e9c6cd0ba525a656389010e61089e59485b1044d1676432859c92cf18941fd41298e3e14dc6b9883b02512596228844f0b99258e2d58a5f0e4d0f4e04b83d292c301e43bc857292bf2cbc26b844d08c1062e2be818b0b6e1a12261c8d10985257603c8944886336fc218495b938218144ab402b934600aa190cb2f08720c842b98608928b119c4a24959965e10e426b84b48a2339e428845fb8bf61982337c84508f912de03e84b6835735f46bf8b2308d62c9433781aa92ab1734207833b07f9206e5988ae1103522f642489c1117924ee0df893a92a7165c4924661934616ac330417f964e04340bf45c9900617224a8c079125112ce4ef84b2929b297c59546f18586156a009c013002e115c378494b9656268c52f88350b560c2a3f4c10302750cd6126833504951d7e3f4875e929317341fe46118cba204c09e42a3854618423eec7670979129e5958835094d1e3e59589a30f1e2caa3b5cad50ed51d3631087e706e21f9c3a6476b94be1f72216c5470859001e3ff876b000d129e59584a70b5613ba242cb310eee2b2c24248538392214a341c68917a61a0a4a2c137070a214a4a0c9a30b560c2a3e9c7e70fa524fe52f86c113b20a8225cc14909710146494813700a20a320d5c1ab027523be0b782a712791d7e4d0893e86cb2cc44778364894f2cac2d589a3158a297c39e875f094e04ac1c3493f95da2b0424d493d8fce188416f493b82be2cf249cc165036924de0b287029253053449444e389c62caa0bec17d1aa524d67cc852a85ff062409e41ef83de0bfa497cb2b0566178a496c6c9070d062e51b8a39031514ee29d842c8ee72c9c2a0810d047d1c4659385410e2113463f0877309a11db66d8876d0f2905f6280883b02fa20e239dc2590e75192636986489257059403a46f189be1bc403a8929828a04da493c425080d24963bb87e10919248e46885f6923f27743234485890a301c241448d89a22f4c246491d9bba070a48dc5b10b7d23ae38c88ea9233169c3488664922f1cd433247eb9d62155a0f5c1eb0fd524562108e7a8f4709bc05f87a28a233a3c21085108b6b16d409e47838b821e0a489caf7046d1e1e40188650c7226ec3c385c10fd924460e687608c03270430048f79092270437741b79b7e06da315c8f7056916fe2df862a921702442da42378c7208da2c5c2550b1616dc12e42039dfe080a2f3c33f0bcd0b36594873f05992416457820291bf2c9440188de920726ec37748ff8f3e3a6a47ccf01040523de42185b081e315f409e80f10fad0c3628f833f061923862b088e091c70b0c42388e291e704e42c286c313f1222635e84b28b8b171459341b995c222220d0c1a1037123b6053844a91d73a6c473ceb1108d0ba60b782e88447088c0d2488f8a3e021410d488d8c5a10d2445ce7910110f0e6d48db10a060f0a43fceef1e05202621a8421118507c66d481f10c5a21fc2184725812e0c0a1d8c4250761187e4cb87248a9b219c30f8808887f2ca40ea87ce864310fc0e8832083e715340f94183830607ca2a7c54d0a9d0c1e0c1854e83430c1c0d045579116155a427c88b1db5211e4458ed882eb05d444741c39bf2070a41ccd891119152e2a58b268c9f219432747a38f462cc2255c4ab164515664768558903b213c5984657908e2cc228ec1cd0cad10ee21d851c902b1c0440a4703903a2cba18bc09f062d1ae60e3870285a70b54169433d90ce1ae2084c10916490c4619e831080a7170c029412991ce2c9a068c129164d02ae05580d08fdb) (q (ReplayFast.packedGroup 6 0x1d4410f821710ee10641058b2507161374204824b164d037e591827116560cf401d80bb0b561f9c1378871036a29cc335863b0eee16fc5928609019a037c19d8b2b005609bc4388b2300761ddc2df8b25165e203c08a80f50245045634d873f13060b641cd839281bf0b6c185821d0be60d6c18281150271033659186f9130100ee1388b2b164602ec2d587e704de06d4539866b165e18ec3e487bf09460dc40b1833b022e260410e880f052218243e482710cd62cac08b89811646037c19e826f036a29cc4388be90fce16ac1b884a302c60cec5798aed165e18ec407899f138e048c05d873f130600044258139056a17cc06686670d3a17d41c38a93153a00ea148cb250b820ca4198884b021e13044c1421d96560cf42d587e70bae0b6c48c85f3006e04e2091c583164d045e5918271165609bc01581b514e602ec43887c90fce16ac33583710946058c19d87bf15e62bb4597863b04d2206404486630cce1a6c407899f0d260e1c08b86090196043c452873f13060b641cd8392822f29cc138826f164a170419483311096043c452898281bf09bc13881b516462cac43887c915ee1f9c2d5866b0946058c19d8b2f095e12fc034826909b605c410e87c901762c8c3f382710cd6176c59285a501be09bc0da8a73165621c42d583710946058c3df8b2f0c7626041488a93153a0a4c260810f11be045c09184e702720e1c2f78666852702f405f82f485231f24138866b165602ec59187e70b560f142ed8b250e9e09bc0da8a73017e21c45f484a306762bb405e8b2f05ea058c2d587e710e2130408788df084a187c148809b0be61e440128b2704b21d74249421d8a5e08741258b26820316ac251402b817609c43358b2b16461f9c2d5802b1346100c149882f0b2e1d32077c0ef02011e6e6b58ccd0dd221ea37ecb230fc21a7a37ac13907fe13aa322c64500e9198651f87d68ca72fb422d40c581aa1a14062813c8c831b3448145fd921a243c59485970c8117ee4a98b288bbf10e423045a98ef6217c16844e3938e26ec200422d8a7e08b2246cb2f02921c0a20cc163024d0d4605d80c10bbd035e59780d71655056e0e3819681af038420787f51656035c09f85a302b62c9434f40d786a21bf413b8b2501ae056c5938b2902a60a9c2c0440392822caa1a8c0e11655056e06b8b2b11ea0384594814901760b4418c86530f9d035e5958a5f139e2b1c36688351406035c2be85a913460c2a070c5df0fea17fc5e8866081af035c4e786cd0fc22b1c3bb85fd0f2e1e6c3d0877b1656038452f8835091a2b7450182c5146e100c27140d7939e1b343f08ac70eee17f43cb80dd02b623ec47e859711ea0d5c36687e1158e1ddc2fe879701ba035c59382ab138e1a0c2e08b250d72106454980e082b717ec59540e186ae1b343f08ac70eee17f43cb879b01ba1e8407086f51656297c41a848d0bf6280c0ad86cd14be0a84593851d165d056e1a88af3058a28dc1bb840309c6056c3bd886e93572c8c2d5869e816301dc15980b089db2cc42a584ed03be2c9a4d2cb2503322d440cd48958cba22540d541058856041409d499b8e7a2c8a176c9bb10ca0bb24c3c80d14e612d2421c5730e3911f6421847c89070cfc24149738ef60b024afca6112bd174e52f85d292df234412e43b186260ec226cc34709b123863e487c309e119561ff86548abf3d84777855f12e6238249ec827164d2306460823e924b1e2c48fc37f1dfd165616c894481631bec2ca4093812602c2481cb230b2e128a478cb2f09ae113425a48d9965e114403a4283964a1704538828291671cd413482de8da329b41bd459d93761672262cb31089a05b224ec5f30ccd0dee4e2837a89332c9426b86d0884f2cac24c84c4852f094414b41c5884e071214bc49d052d214e2f7860308fd1b6e36d8b22904b219c2d0481f804e2c9a336c5ab0fce19b2194c9c706520ad2263c17502ee354a1bacb2b14c2131a1b9c37506e508965c38224832b0654592474d8e9a2c8a028c05116490706226899a8253070409447c7838225ba39dc08b0e7508de0e582368ebf1f9c4d244b38efe12ca337c9d10cdd130e2618b2a8027004c5974637924a2ca22dfc6210b91158e49e8b2889d71c042df43ad96620eb427544f1966212445ff8482866f0cdc59842218dfe0882246ca630ebd10f622288528833123459443f991f6247a1fac8f108790fbe34d84f0854b236415243d38f8e2cc200dc01f003606aa010c023004206aa1dccb290eee1f8c24640ab81562cba113c16f047d02ae0558b2507f20c6418d83b907ea16e418d8319070a089a1dccb2903b6187202bcaf713760cf402b4227844e0554595877b15ee26ec1dc8b2b067a2c8a1dcc29905d9089e1fc8573012a1062055c3f90ef62cbc18c831b1656089c0ed88b3015617044dd83d306f2055420c857286f32bdc40a805685fb099c09640ab9166089c5978b2b06260c6c18c83ef07ea0fe43bd86010156150c597831306360c6411381db07de0fd41fc877b05fa0c4c18d831907de1dec22b818f1096240a17ec50d05fa1c3404a81dd077e0de217ec1db04e605bc2e089bb0dde212c422818f0ac6055435540ab8b8226ec377884b108a26ac0b783b903b6187453885c113761bbc42289ab02de20942a5881f0c6618dc4c3898b01560bf240fc0d5103e) (ReplayFast.packedGroup 6 0x21244e088c7165604261628abf0e29036e0c3802d024218fc4e080bb165e2c9c074827104da18ec3bd836116560554083874302122b8442489c10216028434789910cce16f406d82cb12b5042e4e0810b0b1504262db896e820b00b4090863f13822cbc59380e904e209bc136863b0c12135c3bd8361096a2cac3898109101a04140b1874309322c8c08085ab0f7a12a406a876f051e186c2e18bc70fed061e5938b31005a09bc107412182422cc4593802d04de083a090cb2b164a03a409080e9005a09c431d810482432c9440189cf15c2068c08fc8410242047c0c34105965e200c48580f1112e27042e080a1107a0ad4147877b0629011e593810d12f61c443b98047020906963f1821e825704ac213410182022c8a0afc9cf0ee903c659784d501e10476597831305c1042e38384e70ef60a3c59540f1862601d2074cb2701d203c401682710216057c59580bd165e27042e088030606181c0d2860900ea0c541eb84d50c5503c601683a9042a2c944248a3d04e209b431d8221180a2afc55c8ae1037228b410580eb01e21ef408e4221805a09bc5988481067d08564248a3d0daa29c410a836309d903a6074810b02be00b40158271017a270418186071656200c2e08b2f034a1824335831510220eac38086ff0d5d0696597877b0ae620540aa81390ae20b2c23e415f805a09c4137826d164a1824597849909ae021c25a880d165602f42b9871302c61d0c09acb230b5612a2085c02d04de06940858b2507e61822085cb310a8200b4137826d017e04d408589c10e4a08fa074c271005600b40af8a3d013e024457089cf0dca06e407489870dc5085636a852082f32204481415f805a09bc1078b30826b088c59841338da62222016cb2f005a115422b873e810f1d9c591403d8b2e1b24251402d965e00f44ea827104de09b431d8b31005a1f143df8aed15e606bc043411d901a03a40bc408796622b844e080f10bd204d40998a3915720cc435d8493021e139c3408b27012e24c40af8248805b3f14598802d1b5207ec67080a70a6e05d46da853d1f322cbc01e89d5005609c4136863b165639e405e80bb035e0d945708ecd02fa1c2c2a789c110921b44210811d157e2ae407887bd0f721e9c3ff854d1036021c2478b271b7e0b141658f0b0786141401381550386142409b87191d06154c20d82c3108e157c76a88c31d2e3a3c01d893312321c6c0c381b9145a22ec3698990823b2cc447084f107a615343bf82ca81e32b844e088490da217a40c58331145a299c08786a909ce17c2043cce10f361724591403d965e00f4598845508ae1cfa01ec03d0f7e1f2459781af164a275431d8ae115da2bcc05f80bd06d2021c08e86d501e20cdc2e08506823b2c9459781af13aa1cca078cae1059616ec2f8868b078a0d3408f81210239021e01e87bf0f920a0a01ecb2f035e2c944ea863b01e201fc04386d7017e02f41b48b3110062b84110877f0f321af4278848f070e27a41b8803c81e32cac59781af164a2754015863b017e02f41b48b3110062b842d08b251006242c5988ae1120e242416585b10b7617c410a85070d1e213407845a187a6123c3e185c10a0f2c944858ae10be20854347857d0e8e210409e88850eaa29bc41b44e78b8629cc39c8180894b28045ed89fc893f1e7425e442b8d9a1c9a016c02d0eee2cc4597845708aa1cfa1e2c84113310e2e28380270a1100b601689d5005609c431d80bf017a2cbc0d7836916622b1c57084f109261efc5768af3078a1a3c348838b096229cc19843c5817a02fc1b48b31005606bc05d827104da18ec1b8890715c20d7456387e313aa0f1424f880d113e10ac51d81a28857203450089ff145a1b0c0878b2b027220c4410868a878b12c44398a730bf20cc21c5c80d0baa2caa1b8c94712861a1a198c9c1031606e2031c0890fd100b659784a5005a018c3bd89d504e209b431d80bd0e7e0c4c1b48155009223dc5958b3103022b1c57085c311c20cdc2d082ca86533ac447142dd8cce1e9c34242938d22169c27742918b560b6a116c42b032d04de031802d026d00ae0158b2f0886111439f402b805609c4137822d0f921efc597836101ea0a445388b250aee2c9a148c4c1021e0a442bb8b2685231eac592422d84de09c40158b23165e0d8407a822d0b7e2c942bb8b26845b02f4015802d04e209bc3dc87c3165e2c9c18c8361128a2294592810f14e21eaa10fc5f90ccd082e53984b4832b17e409e41439646165c08bca5f0d9a1b72084c5c30b82042208ac51b0459037e48485e08197069c0ca40698a360cfc2a1850c8077109430f403786760b72015c03b04e22cac59180bb0b561f9c1378871017a02fc33584af0c7609a419e80df00d2045433386910d1e00ac1908b250b7e1bcc01b830080572c8c05d87e704e22cac31d826904de12bc05f85ab01be01a408a86671352267c01d8871036a29cc33580cb0f02050c01580bf165601a434d8b2f022e082c407873f13060b641cd839281971a3c3488b2316560cf42d587e704b2048c09c83010da21a4c59187e70df2039432480cb070d00de1b88036828716fc5924123908a0e5401b411782862c9a08ac52f0112194410b887708e6082c27740698056037c297827116562c8c05d85ab0fce02fc59784af097e06d4034866b04de09a416d830b0112))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2c4228b25011e135c027869303020e1a027c0030b7a0c042db8f99005a131c0058db70a7a36cc0d48dbf01a2070c0f987e7017a02fc0cc8049000e211400185bd113622a44258b2317e600fc7cc863b005602ec0478f0b098e002c38f817d1b6e14f4670879b1b6606a46df80d1038607cc36889cf165e2c9402787bf15da061c39e8751005a0f8c1f684d706760dfc76680bd017e3b84015826f04da0e4c1ce81070f5e3f1402e404f87c601240038845000616f41808b250056273c5918b2f011e133c26e833b017a02fc41f80a902661cf43a883930056273c18080a9083e0fb419d80bb0fce02f405f826f04da18ec134839d073e041c1228977032e092c36486cd0a5a0e1c1b9804f165506660cc87bf0ffe02a40c08133027a069c2f681390d821f5c59541a78cce2caa0ccc84b1dc21a1c04b83bb06fe3b342a18fc500b9061e5088a3d07d20d3412b81868267273c5978a0b0922040e1b48910809f16ac2774003964a00ac02489cf1646001c5f98b2f0c7609b405d808f09ae212c01f8f991e1600b419d84c700161c7c0be8db70a7a33843cd8db3035236fc06881c303e63a3c36880bd017e20fc770826f0ba2013c3dc87bf03020e1c3418097026602a411f83bd0206099c1ec80030e12034c16e8b2a809f1744785837f1d9a013c2d786810d0a03541cb80f107b2150c7e2805c832f212c4ff89f914161d444c9413386fe3b347b08ac715722afc6d485d9004e141409941819f3200b41bf8ecd098e002c6db853d1b6606a46df80d1038607cc36880bd017e00ac4e78ee11ec228f401386c90302297c595418192ea27fc6d48ab9157e14142ec81338a1215543cf82c31d36156c7588561108e3bb478187ad0c2a3f14098c369061903c6364857d0d2a1b444e786e50a96091412984bd0eca07a441b8aed04d604c44ff408f811e00b419d8007165e2c94425827104de09b41b083ed020e04b44bd819707920932047c4c7001602ec38f817d1b6e14f4670879b1b6606a46df80d1038607cc01f8f991e1600b41bf8ecd017a02fc0158b2f1dc209c403a81af06d23f1402e403f800e2c94425802d04e209bc1368b2f0c7e03c426f808f07920f3401f822c82170cec17e40f1805a1094592827104da2cbc31f84df062610b419d803f025a10144d2840d034d03660d780f0811f10941fb812c80c336a40138428809f023c027405d965639e438c813280932cc459780490f46150c593404986a62cc2003c63b04da09bc003804910061bdc4ea8303012e0174243848b047d01762e080d50afa29c40858a2e80932cbc00380491662115c22a873e809f0244352404996462cbc0038b25005a09c4137826d164e012421284df067600fc0c0897b0332065c193805d05f9012605d8ce1014e14dc0ba817d1b6e1e6c6d981a9165e02fc00380bd06d206bc005853d1f3227540168ee1005636fc06881c303e61f9c7e2863b165639e42538a5f067a1c64766837f02663c2c57b88e50b260bb402b8301121e036201fc33b06262c9426f84250092040c39f8061025a0f241e6826712fa013c01f832c83b31f9c2534193870e06920c4c313007504ce7b08e8f08423a6c2aa832881b3265c15485970fce026c36080d90266246417f41878272180c34341218d0a1a2404b822682172c9c06a86810afa0f642a58746800f042c0038b2514e22cac2e082b482172cbc138831300ea1354597827106462034085831300ea04840c38007164a200c003810b11162cac4cb859315ee2c9431d898d121e16c41418378830f001c592815f16561094593833b080a0c94016833b084a00ac1378269025a0dbc0ab863b100617041cb415f947a1b541b14157939e20c40c4885b02c6205a090c2710626039a085cb3106a61712082c5e7166103a65988729174a0eb2003c63f000d02a62a585430921001e05d826f164e001c02dc20f1661001e597805b09ae29cc38f853702ea33840be8db70e1636fc593800b0a7a3e64747802d1dc200ac7b08b2b1cf2108415a854f0aaa17043cd80d103861c6474d8eb10aae001c05489a3132e3b34785837f108e156c77685611e061eb430a830d1f8902a6138866b165e135c53989cf16462cac3f385ab01360c2c1ca80a881b719a434781a4815320c41c3400794e60ad42e085c309ae00ac4e7837b164e09c4137826d0ef60d8446381070aee233c46588cd032e066c0b1874304a602a44e789a9110621f44fc89fd106e0ddc0038b2281532c8c52f85ab01360e541c3405b964e2cbc015827104de09b431d8075096a2cac3bd83f307ce0d844068729020e15dc0cb81630e86016c37789cf031202a40cc8181177e170c25184a9164609743de8767018902a60b1880d16561bbc4e7897b05422c8c133894d0bc500b659380e9005a09c40c38105139e2b8406d870702be068c3dc87bf01520c3427840a9805a048431f80e9030e0414570827101b61c1c0af81a30ffe273c0dc86d11092270455f837703b2061c08289cf005a048413880db0e0e06e44f48abf021603a4570815f03461ffc3de8193021e28dc44b866b0da221244e0826f04da18ec0478157061226444ad85c301520b2c2d9819b02aa06c4169873e83b304f41ee81d88217061c0828ae1005a048431f80e904e2036c383815f03461efc4e787ff0f4e06e451c866b0da2) (ReplayFast.packedGroup 6 0x12e204cc4a706262eac40684bf16562c8c08d80bf018202ec05e803b08260cec17a870d03b602941a886a10bd602242fc80f516461fd459585ab05ae1f040b186c709821c4c09e810f022602641b140f5964a137c1538583085a032c23784730719029608d80bf0826076c05e870d05ea2c8c59580bb0b560c4c01d80c1005612fc25d8bab084a14bc07a822504f61cd414082bd0cca01d4044869709b60864125832f014a10da08dc4250626046c14a427382de200c139411b8626106408d833b124d10665918b2b101a109418981c7075616ac209833b0a5e22e438684070366102415e8089091a2c940938793097e12ec4068bab083201d44368218894f2cc42a1856c8923054c006448f83be1d72018cb2502921b6401887f688a72c8c52f810087170e2c41d88390fde05fa0a3c147051216621eac3a9158e0f5221bc409086d0f0641883c08197032c59243e38c5a06ac22f43cd805212241f1802708a50db6207836c85e3354c05341bd83f206f200fc425003e0bc408540cb879a0f24065448b881e1a6c3504487935e263c4c641bf837e07a424843719aa60ef2136ca5f0c99075e19f853f03ae09b219acb2314be0dc20b6c9cf13aa05b2197c32f066912061eb870a88fb15040e6826c88f31fd44d543718b460dc2105c20b0979114e6de845e88972cac2d5899708b510a65938dbf004e371c48e441f93de27d418540a7814e20ec41c87ef11d910761dd8d52838707ec0e14183878a0f5c29e870b030502ce1ac80b288373acc42343f79d66213a1f8ceb30aad0fa6758884e87cf1e7c74e41818e3206021f1cddf0f290f662638db68017131c005417582ea36d21ebc1751b6d0f160ba800a87871b6c28143bd8db614121ddc6db1b650e2e38f850081cf1c7c29b40a7814e140203dc33b00f5005600a80e6808f011c592412982520e2a0d8c1b11651088e37c8222875b023432a41b7825206da18bc9df062d0eae1898722851f0a3c597420f841e2cc20abc63302ad0e764c48b30822b0cfc08a42978a4a0a5a058cad30e8101fe03f80b0872b25e459842e181020b8211ec23d16610df631d88b286f7218c337437990ce13aa1b9c6f30cee10aa1b8cb230fc219020e1c53d0385060e46481828387070c0c14365964e36fc013854486b3029c29b404f964e36fc013804e8663252c5914283964a1bfc141432d8a3a3d82141cb2510060a0a193c32716462cac49f8b2f0a3a2c9a194ca730bba0d845974327965623f41ff878f16450c962888b2a862f1b5c399431589fa0ff2188c3530fca078c03d43098a2a114a181c41d04750bfe0b782a708f10bf631c8af70b390b9e21281ba85c30234165873a85bb3b840b542d39d9a145448f42c7958e273c334813d17da0c5a08cc9d10ab2046432342ab8b56166a127c5191185024e12783cd01250a86407809a851f135c2ef42718c7a18bc139426f96620d4c1ea426d8a3e1134286426b91862244224850e83370ac40cd407b863215cc2e6807b070509a6570897884a720ac09c424980b6249a122c5f90551089e18c831084471dfc40187d284432c8c040807714be168c48142158a962b841d6420b84a62c9a0bec5c102f907665928d6908d603aa0e1c70b119106c60a38826832f1a6c3074157921e214a073c4d70f6e0be424a405b965e09c40cb83130362039c191880d0386200c05d802b000609bc1348b230de62cac0c689c70c3e16ac04d82db070e02240ab805b164d070e0cb863e8363065c31f8b24834f17ac06d4197832e2cc4597845508ae1cfa0cdc4e50a75065e595826904de00ac00189c7032e02ec5918a73165e297c2d584df17322c9430f88030de6026c16d818d070e02240ab419996460404496809a832f000c1388197138e2cbc1898b2b0c3e2cac45688a108b616ac5914197965e0c4c42a4187881e25220c0c5510aa6112474d417f8e3e112a0bec9c10d1904ce5958255116219ea096c7190aaa3a6c16184f6820720c451d84a481fb130c46885a70ca503c62b982aa81d735cc41d40d18b2a0db2054c0eb01fa098a04bc38706b1023e432891280af2ca440182e6809f372c6f04049949e294459e40079d1e10844694003965e000c598800708ae115439f4007800609bc02d8b268007000c1388007165e06bc18180970b82200c137826d164e05fc1be854906c20f6418a82c71645001e02480030c76001c2e0880317e61bdc06a875b0daa20fc1cb404984da09bc0158b2700060c0c04b8007107e18ec40185c101aa174437b8685144204f40788b228007000c593403f90262252001c02b0092273c591863b017607640038049164600fc4e78845109600b419d800311ca0fc409683c9079a023c003800300922c8c31d80bb11ca1f9c4e78845107e226c595875900ae171c0278386811f09742e185bd06022394592826f04da16cc0478b2504e209b437c86c10b1a043c4bb81b10335023e02b8b2a809f1be43244003805a0dfc76684c7001602ec38f817d1b6e14f4670879b1b6606a40158007009236fc06881c303e600fc74780bd017e2cbc5928ee11ec23c2c0478f9909ae000c44d8ea50aaa0b0c2ad8561009e2b1c6d480270a0a14243cf8e9b1d62211c7768f030f5a18547e285430205013e0248b23000e20fc01589cf165e02ec670879b0e3e05f401f8e8f0c76)) (q (ReplayFast.packedGroup 6 0x64e0c989d50619064e2db832f16560cfc591819514be1b3434d8193158e16e20c9c10305be17544fc81930ea2269a0cacb2b032a2b1c32b43418be6050a197cb2f039a1d72195c5d710aa1752193c219037906563f18b230b56297c36683c105be02b40ca8886832f265c0cb426b84d63b52051c09101450286050819285bf024404f85d4850f265c5918143019a20ac49742118eee2cc20adcb2715961ddc2ff87e30272165c35f828705be23bc108810f02b502be6df80af164d0c8e1dd8d52825b12040c188c902590c562c783e486231ddc57b896885a70f44214405d965601743d987e3037907963f18aed15861c520d2c99f119a116a0cec4a507522672091c99f06ed044e47f81e480d33a0c03440f58dd20eea057c3d1033902b605780ad0951031e563872e80bb01743dd87e3037a2caa034c3e701e9017602e867500d22cac59186cd17a61ffc40387e3037a297c110809b01ee1ef44d4899f09a216141bb882b13f901a640387ff164e017459180690fc616dc59585ab14be031c59882b3158e273c3348975113e161c56b85f9146e16b444340c78676150c19c8a5f081e1b3456380850fb61d443f440698ed62caa02ec05d0f762cac3f181bc80bb0b4c5e98675164e2cac59781130e6e05bc2e1828d06222c8c0348fc519c2354c2d5833b103a002c1ac82f107b214f424087ff100e1f8c2db85bd1cf2153c02e80c706320c6c4ae8b26818f026c07b81a51352267c12c81bf14b2299c066812302710176381842106762c9c1bf8359090236fc3748f991e161f8c0638ccd01360a8433383bb0d360d3c35384291b8e0e84013805c818f0cec597840f0c3202d405c80d080d30cec597881d0882123c28d806905c21c0c00081e10bf617cc07b848b030e186416c80c707110c462ff89a30cda2c8a184c22712510b860f1806885af23f424242d385a6219459542d39656265c33a8b230c5e19b42f98745028506f659186cd08a501767708ecd1cf20604161855b1eea3a3c42888e71dda3c0c3d68205037a1e2c16e88c31d2e3a0c2448de900560172159cb31139e0e7214bc091013e028e05182c6850315f4501408f932e0a64047427790c6089211dc353080907be5938dbf004e142a0f2c6cf0835067e013876c833b371c0c7c0270911051613b878a826f021430940f78fc61272009cb2f0626004a046c51b09d1022e19f836681032cac195869b0f4901964068958808718ec1fe401d96560aac00e4001808636fc59382971e160ccc747800100ca0204310813709fe113422b84411eea3d840a2808b1d9a023418482e116563b8421080db01ce0dfc6d483c5004e0d940ba804f033a04dc2208145052e2c9c22b808b061202043108043011a2cac06d80e71b5205d4027806513ba21142708a8d078a0d9401380f710b60e1c170837f08423b847668f61089a3dd427e84ff1b7e3c2c1998e8f000233841788db11b8e10a40f985550586156c2b08567031e1a6c04d8b22831f063c2b983ed00fa0e0a0cec19d0e7e33846f488c91f320bc40f98db10aaa371c16184890ab623fc2b088e70ace3bb478187ad0ea63dfc7c7852b0066068411d85291f1a3dec7b4878b05ba230c74b8e791d05067648d8294831f0dfc2108ee11d9a3c2c1998e8f062a1cfc6f4848911fe239c7768f030f5a1d4c7bf8f8f1f3214ac01981a1047614a47c68f7b1ed21e2c16e88c31d2e39e4741408b93ba21140458327075a2caa0a2cb2b14be2c8a09bcb27061902364318b2a810302044318b2a81032c8c0008281164e0b4c22b8b2903be03b40b1806513ba2114040808b011a13845468b2b00d2297c357406590562caa021cb2705020acc16b814500020b4c310834701020234595886306f620ac11288d109862a8455484270bee1a6c130898712be150c30f81e509ea110418d8137031e010402180650712067c0f7819c828b29cc22b814503c203b425a89871656058c23b837b10562a343ed43098002173418842d793ba21140458327075a2caa169cb2902920b32159c2b310c62caa159cb2b108a23444194297908a164c595428185660a5c140844d0ec10ace0e68b26852f14fc140c281164e0c32140cb2514e2211427f84fb09fa115c59385c105020a5c59582b5138e138c1db8573012a0e0c1b783be852f000439f8b2b16521b4431085c114e22774422837b056a2a8454c8aa913661d1c3ef846c85032c943008b2a84ef0c24169424b89ae208a112c82b0add08660b28b2283b318841cb41b39dc222ba08dc7eb01820fc2089c62104c22c942df8b2281ff0e2c0ec8d5481f711ac476845e81eb239c20d80c188923a5a04cc095068212da004cb2301ea104c00488b90e1a14bc0e383ab067602642128313088a119c39f8491052a101c0d98b2b0c461a6c20684090b561d6433186970112024c25884db099a092c10c821b01f61ec413380c081eb026420988b90e1a0c8a060c13b0a720a5a004c3ab0676104c253842506261fd407a89d50872111439f8295080e2cac34d85ab0182119c386813f0c46122c3ac85f302262cac2d5816104ee0b5c14c82b302721acc1c386d50012296452184a101fe0d8a089c48d164903d61d587f5082602641898b2b007616ac257870d03ba022415e40098daa00945188009148e1aa2060c1dd01120af2052c31309be) (q (ReplayFast.packedGroup 6 0x11040018015164e002459589bb0c5e219403f80d704b9016e02d8294820b2cc45938543002a077c1538b2f0292037422a84570e7e09bc106827e81ef0a2405d8598818718bc595825314be16ac122859f0baa1be4061815a81bb2c9c00a8b2f01ba0524153858081bb2c8c5958a5f020a2b1c3bb86cd0fc204544e787db1056033414386270be603dc06e8796820b00540824115802a2cbc59386b9022904b625d84cf096904563108b2b022a0cec00a87e300560d3c5918a5f0b56198c18585f31056050a08ac33b164e0054597848f094e002415387e3005605243bd80ab16562c8c4d581bd0d9a297c2d587c903ca04d40d282b315ae2b7415f849900060454200869b03ae0d043314115938e1744162825c81af1b4457b877702c2167c46688cf011e1a4c4ef81be812b0cec35880ab0375011e15881c4802b2cac0a78b230d9a2b1c593812d0a920254597804705be00544a84047965e02540a78b27025a2c8c0238af701ae103c19d80850d9a273c5638549043a174c00a8751071207d4109835512c2061a06bc6cd139e2b1c3b580d704da04540f040479646053c3f086cd0442297c4e78ac7165e04b426b8b270eee025431b81650df21bcc1468085065e103c16083c9045e174c3eb86af0ea2283c318838905660bfc27c804683c3283c1ca4115844e103c19d843905c204540f08948831710e42a482f3092e092a096c6210552053c4e78b2b1646025412c8b2719c20d6419986cd158e10843688e8f06fe3b347cc8e791eea37a45978ee105e204b41548b27012a2c8c0a7833b139e103c0428b2f08e20b5c0c58af70bfa02ac25684410f6904b67b087d7146e28e4096877715ee05842fe886504bd04b678582811f8a04b216bc40f067601e421e86ed0ae60b640c3423b881e0cec220851b0eba0b840f0823b12aa15ec16c839b0e9509660a78b23012a2cbc26f89cf04b20cec20783130cfe249c0c58af70bfa02e405a864506d21ed212cc63904b10aa65918b2b14be20d4201428d87f21dac2fd851d05ad0a0603c830d08aa115c2e683a684b318ec173422f88e20a3a0b6ce7916563a3c21088ea802b0434008801502da19820a7cb270cad050674180068247170c2e0828c81632bbc058409582460aa45918095029e050459784d7044e0c240da831b128a2c9a0a7cb2b0c4203dc34880da812b2cac1548b23050e2c8c05082a902462cbc5938549021a08bc0a7830911de0254460422f965e135c0da80650ef6033419e813904b22b1c41586cd045e0a02157ca5f0df21bec35742878d9a2b1c3f18a5f0442033435741d78d361d144318b2a82d70ddc252412380060aa4595816b139e2b1c31080a10146048c5798255164616ac52f83c112ea036c0d38387146e28e426587690b59048e31082a902d6273c59587770fc615d426988071646297c4ba81e50246069a0b5cdbf164e39e459582871e1633340738de9165e3b8459186e901c23b347cc837f03ae12040c188c903020b0c2ad8ce10646371c0c78e8300d23bb478187ad040a05ac3f18937037905ae003816b0f160abc28e8fc481bb037405b42a98cae2c9a143cb23050d094e3178b2b0552265c03f85f304a624ba143cb2b0552297c2f98286835b197440981ac8143188404f80a081833b84060425f890e15d459e40c184be0304776434b9dc2156c1bf40c187d203041fb432f8696120a18ace851d2e093a078c3a101e10b0620780850dd60b02078c1bb016a03c216fc07906110b76232846312fd09a659889cf04d10b0604283910ba50876238895883af354c1c541b380ea21540da89d5020506b640281aa832706cc3c541919d9a0dfc42b40b1932a02c20c5caf70c6d056e3f08a5f0855034653088f0818f0d542b940a9860a04f202ec62100062cbc1d7805d035a0b0418d831903ad000e3108b2700062cac0548b2f1656000c28e876b164502a659883f90b7a2c8c3bb8b2b0006268c2ff805d0cda19c41ed825902b5000e310800280172cc44e782de800716dc5e2819316621ddc595805d0fc62c8c0058b27165e000c207833b015202d405c80d081531f8c02e8b2f03262cc43bb8b2b0b7a2c8c0c880030676186418c831b12b9002e5638a5f0d9a0c54334400383262cc43f1877700ba2f14005800309a62bb459585b716461b4456389cf14be1b3409a80c7164616ac04f83050eca1d8c054818b133e07a20c5c3810731031e050813d031620c4501400b9656064c59885b71646036c5938ecd1656108459787e300ba064c59887770b7a2c8c0c882951d1e17046b5800b1aa605dc666838b07ae14f473c86e919c20eec0d4854f0aaa0b0c7858f991f8a0dfc19786f906a22c8c37c8ce1165e0a547478f0b1ad63e641bf87c91d9a10840058d5302ee33341c583d70a7a39e437483bb0352153c2aa82c316462cc436887771f8a1f8c1598a5f0d9a031c56b81351dc236fc214855b10a2239c7768f030f5a0814157878b05ba230c74b8e83025235f4362865d0ee216b410e43519bd2232442888e70aba0d4459186f90dd2354c666833b0f8e35fc32e8705087a08dc4c2821c86a33a0c74b88c31daa3bbc78189cf0f5a0814157878b05be0b72197cb2b0fc606f206dca5f01b50b7e16582688323023c37c8190852b10941898294832718840c98b26832b103c2e68313124d) (ReplayFast.packedGroup 6 0x84c2478f60834b37a4464816d0c861eb41028567164e36fc0138dc70912010c76a8ee90f1a235c7c781db0cb214740f3418594e2273c44281b91476225a0bec6050d1e05f2094c6e9030901860d28ee106fe3c2c7668e8f1b52333407f8db101ce05d43858147165639e4210854f0aaa3e64161855b164e36fc21481c102da190c3d6820519c21ba46b48b251646354c235806102520c94742849b0a263b541008ee90f1a06f2026c45f009a0ef20decf6b02f20ccc0ce81be834b2c943008b2a82e73da40bc80cf02e606f2024c049043905ce1998f8e82cb3e6459781a71ed211f40bc8f75019e0ccc46e415782a21c3439f80988193032459240cf86660592024cb291656069431186e919c22c9c0e3802710ca265c0678f6108423b3466680e71b5205d43858deb119205b473c81c303ae0b0c7478d69164a2c8c6a9820d08d6297c2d581690e8a0bac0f181b70e6a1fcc3fd843101ae030c02183250d9212ac13e8ed50a2a0864306829902ae3e64039827b0c9e05bc57887210f0601246df88370c0e07f43eb8ee1069623e454f817303da069e7b48179034d08365918169165616ac52f8865132e049c364829d0c5200720d3c33302ca069a0d2cd69199a338437484c9164e009c78580cf1ec22cac2108ecd01ce36a40ba80ff0e1637ac464816d1cf2070c0eb82c31d1e36c45928b231aa611ac21883cd064a3a1424d8ed50a2a055c3d68dbf03fa25ac7b4817906fe157410085610a463e44199860102ca3e347708447034a00cc0d040cf819e2cba0f5cf6b02f20c74295865900661c5c0d0843b025d04ce3478666819f2cac5928b2314be16ac099899710ca105c225874505d6107c4f589e313e6049c39a87f30ff607ac255860d019e147459340cf84322cac43280d7132e2ca459381c714e207a436a825b146a033c187889905d209ea0f5cb231656297c0998865132e2c9406181e38b82188c4dd80d2826704cc28e8b2682673c2c6d480ff1b6237ac6b48d5302fe2c94591846b079a0ccc59380271d9a010c76a8e791d0635a4666817f164a11ac07381750e1637ac4648e8f10a22cac21081c303ae0b0c67086e90c0210c46df8ee106960304192851706fe24140f181eb040a3dac0ce8179063a10bc0998f8d0419088639a8126843b195c59340d381a6099207fc0e701fd084e3d68205033a235c0d3c1411f1e069c0d041c59d1e39e4428804303890836223812f03410716741834b018207120fdc9c7137606ea0fcc3a1071d07d66a9838a83cf3e347b0865a83c73b343c6896b1dea3bdc1ef851307c20f8c19241e1814e354a0edc56b037d06f60a081bc82b73da40ad41d79d1e155448a8180800f2cac73c8006838b15843d6856710c206fe0a08f8f037b06840d3c52b025d05ce0fe8f0102e5069621988a6833b07e42b4417983f23e020b2c7530ad1056e3a98f8082af3bbc782414f83f615120a3c3c50a7905067e2853082673f1429a412f9f8a14ca08ccfc70a6104567e38532820b022423f40fd95ee2cc2023c547008d03d60828b2881af069459540b381fa2caa03bc0a701e9008e03b8334803f008c00f408d811a079a04cc1cb013102c604683c281471df40ab408d87160eea00ac015165d01ee059883a80bb0b0c2ae4043965639e40a0401586620024021831300ba005422a8457068e0654021405d966209a418883570cf9010e2078015164e002403d80430882110c22288ab04d21734188835707f9010e03d8b23002a0024595805d067a297c366884913aa03c406b884914be1b3420789d508aa115c1a38043030e02c4234808d12da028a06bcb31001625d450384b2811b270451e808d0ac901ee00a831b00f6119c1a480d680f72cac00a8b27001201745918b2b14be2704366877b0fc2275412e811508ae078c03d4115966209a42e98225121205e202ec05d16622c8c1ae8286808718e4021410595e6201c26940f193820ad200acb2b001200541fa8119028500565958b230fc21b341108a5f0012041459380f1002a0024188823a820b033400540f196562c8c3f086cd04420024078840f16562c8c3668a5f164e13641a387db0ea204da078cb31001609a44e7831102aa0d5c07882c081ef270446240dd84ba139c46340db8b561a7a06bc2dd08cd014617b8050800f3a0c0038ed48187265c09940a3833a27fa046c12f07ba1814341407f862e1bd200acb31068e0232004cb2f002a03740048b2300fe2cac05d8439089a2cc4227845113aa174c41a80a30872113459889d5158e1b343eb8777141e096a051c1bb06760b044aa839f08b215ca03fcb2701ba2cbc004843916461b343f0844d16622b1c26b89d5002a052459585d314be02842d587d710620dcc36c813506b61dbc09e4009820a03744ea8b2f002a052459180090006028c5978015029201fc07b8b268147028c07b8b268147016c3668ac70c422cac06d85d30142297c3eb81e50b56069c0518255146e28e443a831f04b901fe08280dd13aa00245638b230006030a004c0dd165e002459380150056110c038814680132cbc06e844508862eac00a802b164604143bb89d50292000c593800900fe0cec595833d01ae122c34d80890be6026c0ee857307f6172c4e382b5107e21141c381390b2e192206bc2d1063615cc0ed809880ff2c8c08280dd165e)))) (q (q (ReplayFast.packedGroup 6 0x27040b58b25064e000c07b82b501e21dec4ea870683cb188402c41c181420bba0d9c059165600340008b2f0c422c9c05083470a86083c0c487cd13aa17ac0e0857d17da266a0d1c32709be06ca08ecb2b001a01640048b25035903a608e8219022d01660068b2b01d22c9c02c8b2f0a3a0a5a02cc059165e147459341438e0e039414d405980022cbc5938b2b001a06b4592861d0c4a03a454f86e115162ca405f80bd00b104ce59187d714be0d6a095c5f9026503e65958589027a20c409540e9964e2cbc594800d165606b408b8b250ffa02fc05e836901d1004e1a686668003003459581ad01f2004c0d18b2b001a2c940048b2f00021ddc563814312121cc20e9c597104a04e2081c277028503c642487e3014227040b580f104ba29cc3bd8103036604f20d1c00d165606b459480f91656003459381a3165e0a5c24741a3964e2ca4597848f165600345928b29165e2c9c370861d0c4a03e405f80bd158e273c02c41979646027c04886e514be0c120b5c8cb04aa0e1c10f40dd9092270415380dd1066041c1944059868e0da439a851f040e2c8c2bf85ab07821b3402c83a4820702740d186210bd61ffc40389a910f2267c43a816a81f321a45934013965600340d680f9165e2c9426f8b2706260d1c0068b2b036e004c0e9814903d6176c42a89d508aa0b3439f81030142065c2f582c683a72c940db84df06262ca41dc87e301421ddc10e82190c8a15d407a885513aa13d40f28297020619a41c385a70bd613bc4cf875102d503e659780f9164e0d1c59284df0626003459581b7002607c40a485db10aa275422a82cd0e7e02840cb85eb0afa129441581d283e32c945978b27036e03e41a384df062600345958b290fc60284193885500ea27540e041d39646050c2f98290838306242a185eb07aa17520dbc6250c4218720d6c4791645066e31080030d1505662f982ce822f045c591412d8a2a2492093c37f10fd032e1bf855c81531d2436486f312c5026636a8b2511462c9a049cb2b1646297c185829d1056240a031cb2b1646297c2d582ab12320c2c2be88310152098a006c00d0cae2c9a006c063025a3d845978f99164e003459180611d9a3a3c73c80e71b52079c0ba8d5307161c2c2a78b2b0842155416181c100921ba431083331eea009c3f38db106fe024c186845708aa0d1c28f8b2b14be16ac39f8149013204c42b9804b056e0d0c332830b106206fc0ac8386812737a412588c91e1605b42ae85610ace36fc6e3848900863b5443f87ad10c23e3c32c81d31ed21e3428a8325022218b2006cb2f06261ba40318b27038218841998f75004e3e641a38b230fce04b47b08e79199a039c6d481e702ea354c385854f1656297c2d5837f084a062415082bd0556246434b86df01263b340d680cb164608ac0068126819735ac670822f036e06047418069058615740f88b250336137c18983470a3e049c1248149054e103406581bf082d07c66f481f1086a093c76a887f03da159c6df81290a2a080c4308f8f0cb2074c7b4878d04963c2a0e9cf75066619ca07fc9b1129e0ddc3a34063965e2ca403180ff164e187403e80bd0261018e0318b29164e049e1d8830d017a02fc1b4406396562c8c52f85ab132e2c9c0318b271652049c5938b2b001a2ca2093cb250c3a01f405e813080c703fc03084170c3a1d7c3a883eb00c60af204bc1d3164500361898623132e147c5918a5f0b560c3422a845702ae1cfc11a83430132049c04481310d92085c0068423012d085e400821b02c608820e9c0970d92049a096cb2f0a3a2c9a032c387148e0192088cccd19c20dc2041cb27004e36fc6d48ccd19c20ef44468082808f137402340838f12230a040c82d165101f659482a7022101963968386808b33340414041965e135c21c8b230fce01d449c84a302c62c9c086814d0a5e089c2a48929070a08dc0208045042e05bc1be402b965e10e4591852f00560c840a4825303a60d2403e845912b204b40328081097e0e7c1e383cb07460ab415187a9053d0206040838c81071ba404142538ef6182211dc6910475092e19e862115ee0aec0474245921e0bb211dc5b7134108be0738da902ea354c385891d0dd202c2112cb270a92164209dc62310b22cf2041cda91aa602c440f8488806f0cec2978083006e04ea10ecb2f04c21c0a040c751010107ae59784df088217720f3c175028d026e2d5809b122e09ea0dfc751011224841c640339f1e00ca094cccd19c204a2024c04900c22c8a0cec3151da905f63d68ee110ae3dac0bc834b040a05f4199819c82fb20a40be40339eea3b8428982011ed61c5c2238033034204bc1968302837329c44e78884834b2c94538845c82fb07ac32c8f6102f906160a888d882fb3da429183331f1904465948153017e044207fc04916460186595883514be100a024c0490cae2c9a024c049165d0136310880302f901265928049009a2cac1bc8283011d013659280e71b5205d40a380ff0e1636c4024806106fe0ccc7ba8f0b1d9a3a3c5958e79084206142a785551f323b84161855b034a2c9466680e71b5205d40a380ff0e1636c4024806106fe3b3473c854f1d1e2cac210855505860614770855b1f320cec1998f751e1635a4593802719c21ba42648dbf0852371c026816d11d2190c02187ad1daa0814774878d02ca) (q (ReplayFast.packedGroup 6 0x647ba8f9900a500665938b29054e1b8430e8149024611d400c81f704a60d5419488bc8027007c5948b2f164627041898b2b14be16ac0008b310676062421282950616259c418803316562c8c5948b2f03120a5405f833b062610944b3801f164e000459881490ebe273c570801300c500ce59285c101a619dc11d8991037212ac26a81af0c89007e0018b27004e37ac6d48ccd1aa60e2c6d88dbf1b8e122407381750e16232473c8e8307ce079c183818102362c8c0308ecd00d2032c5948b2f1e163b841bf86430f5a08140198b2300c20dfc59380271b52354c1c58db11b7e371c2448e7901ce05d438588c91d9a01a477086431d060f9c0f383070302046c0658f0b0f5a081419d8b2b14be16ac00f818906161ba44188083007e08247cc816502fa3d84094848d1ad100ce02480430292187403e86e10412338404086e9077a18b4192851304023dac0bc8033051602f45938047054e15240d784d708ea09440fb83550afe0d8417c86a3104601ac15240339eea0ccc2b380328027135418980d9030a004a018c7ad040a009646b81da80271094449400380262cac0188865164e265c00180011662188c4dd805915d62bc459187f50b561a842cf82ab05d61a4c34a813b004a019459288d500a9019619d8b2f015626ec4328b290292209c0da83eb14e61a9c2c583cf148e1e7449d40599656000459880130c4600c4176890d164e02ac4dd8865132e000c5948b2300b21fd42d581610b3e0aac597805505d600945928149036a29cc0cb858a80b32cac0558623048a202c4cb8b230fea16ac1558b2f087218245928a5f02d20ae2018c0011662004c5918b2b132e1fd42d5815902c2188c405812b0b3e1a5402c8c0115e200c44b886b513ba21ac35982b9070e19dc0328a590daa1b1c24f813a8063004c5978b2b1646000c4cb86a1011200c4593405980262c8c59586230b3e1fd4095880b00022cc44cb85ab02b2058402c89710d6a277448682b9047a296401240599656004c4cb8b2300062c9c59786a1011200c659280e108262ca40ee81b1017e00c202ac9970fea16ac0ac897080a70ccc10940378036008408540318676119c5928149054e137c0c482f5014a1a8408380ed01de02244bd846f08e62172009cb2b035a004c0018b2900022cc45958b2500b22c9c153827b0e6a2cbc24688270c4a02fc05e835d0256119c59185ab14be00c4570819704aa03743bd886702860ffa018cb2f051e182423b80c680272cac2108013035a2cac59781891d1e3e6434d8b2913461ba4670837f1d9a3b8400183331e1637ac0008e79199a039c5928d6b00b207841eb841d028e06a418388c90aaa05b416180cb0c862c9c30e8d53006202fc59780bd08ce0a3c086822708ee1b9a018cf750426082402187c70036008401b4013965606b459584211dc2000c1998f0b1bd62ca40008e79199a039c5928d6b00b207d41eb8ce1028e1ba420e8307035223240c08b27054e209c13d86250e6a17ac0958b2f091a3a3c42887eb1f322c8c6a985ab0d9a297c030830b026a3b34418837f02da184409e855b0c861f1c043804309320824006cf750425000e59581ad16522c9400180011662273c5638b27054e2cac02c827104f61cd44cb8b230d9a297c2cf82ab016d000e006800116622cac0018031052e08544e780530c022cbc14a86250025014e0008b310062273c5958297164e000c1ae800d158e2ca459282a700b2209c13d86250e6a04ac0298b251652003431f405384ee05ac06e877b10ce0ffc335870711e6038c43a85ea80632cac0d68b2b164e00345948b25054e0164413803104f5000e59581ad1f322cbc5958b27001a2ca40008b31164a016431f88270dc206dc01889cf000500c605f8b250c7e0a9c59787f709ae1264230803100de01b4029837505ca015202cc14b022d006659481af0c3900360008b31001a0a5c595400d9656003400c860100022cc40068b2b00322c9c59789d5158e2ca459286e10c3a06dc39a81af025605ac57088491646018c2e986cd14be21d437180ad01ed00660068b271f322cbc4ea8b2900b218940d7801880b32cac5938b2f0c3a2c940d64019965606b4001cb2b08423a3c3748ce11e1600045988ac71bd639e466680e7164a35ac37081e10e6a0f5c20e812b028e06a418388c90aaa21443f58003031e2c8c6a983c10c220232009c11f070e06242f5813d0c0a175c00c87f10ff2270c07f400d965e0c4c5958b2713aa00045988ac703120a54312800d164a06b2006c5eb165e2ca4370814909be1cd419540039ec23dd419981c480030004597851d164d0006595800d0006004c595800d068e000c365800113aa28f43eb87cd0a862c9a009c2970bc9000e59780030a3a2c9a001c00d00b21f8c0008b2b023a03c45798a9f152a2bb413b86210006004c5978b27068e11f2009c07f109217cc00987468007000402c8b27023a03c45458a9f00ea18845928b2b001a01643f18327000602844e08541021a03444b980f90d2216dc090407580b200040788a95153e2cac006811d165e188407481b301d20d1c189862115da2a7c5798a8b0fc60c9c26f81a300ea13d40cd80a103821ffc09e899f06ee0a4c3a8899a83672c9408f80a1100616d2078cb271656003402c8b2f023a0d1c11481b303ca000e42487e30c02) (ReplayFast.packedGroup 6 0x2cac0048b2314be002a001c00100062cc40e68b2680072cac0018997001a2bdc1228b2b164616ac3f3833d012500360008b29038e2c9a001c00300c22c8a001c00306fe3b847668b2b0842004c7478e7901ce36a40f3817519c20784385854f0aaa0b0c2ad8db1001a0ccc7ba8f0b00022c9c6df8429038e07340138dc702da37a42448643008608247cc80308027000400981cd164d004e001837f1dc23b340738da903ce39e4009800d16562cbc02d8de9060e05d40fa870b11920604161855b1b621ba41998f751e162c9c6df80270222371c244862d1d0601a4404864304123e64018400d965e0064001801d1cf23a3c6f480e71b5205d40fa870b119221446d88dbf1b8e2c9c01384891d06010c0608b2b0842079c18385550fd60d2c78587ad040a00040e686e9022218b419281931f3206f459180610019007600c84c5003a08ac591401d8006000459381c90396152418982fb084a0cec35b86ad080a08c41b58050803300040e38b268027000459481c7164d003677081908007000400181cd164d000e0018001039e19e44248b3115c2273c5958277164616ac3f38a5f0676006437c80e5047100161bf82028007000459481c7164d00065978005164600cc5958a5f00061f9c2d5862f00022cc457b899710ca0074122803c800b2c8c002801f1e162cac0008b310006004c770806106fe3b3474784211cf233340738ce108d61ba403d83d7028e12042a785550586156c6df8b271f3208ac2d58d530dfa059c03b8da900920b4c0148371004e05b4474864300861eb41048205034e3d84199802b0019007e0028001166208ac001805a80271bcc3f380a90b82013444b89c10026095441e88bf04ae1b043958962802718842e0827713820b8c30381d2800b354c030837f00263b847668e79000a37a466680e7164a07d41eb8003001236a438588c9164e009c6d88dbf1b8e12240348643028e0c1c0c082c30ab63c2c3d682051d06338437483710c5a126c1048001004601841bf80131dc23b3473c80051bd233340738b251ad607d41eb8003001236a438588c9164e009c6d88dbf1b8e12240348643028e0c1c0c082c30ab63c2c3d682051d06338437483710c5a126c1048001084a0ccc7cc80251eea0bec01b8129003d008e192851304023e640de401f8a2608040de40198c4e2cac2d5833d0045004e0028013164a35ac7858dbf164e0004598800316563e642108ccd01ce07d41eb81471cf237a418386e919c210740d488c903023a3c42887eb00c23b3447380cb06fe354c00c80271b52011408880430c5a3b541928127025a1eb4102801f1eea04341128173037a3d84100818b035607f2011c9c1166204e4165860701be0414249895707520f3c0df838f0d360c2a00fc12701961eb410283330049004e18980030c421f9c0008b311656007c0008b31000600143108b2b04ee0cf418087e701ea2c944a58013164e011c19d84250626297c2d5810d0a9205ec4e7804103120a840b8840506160b6c48c82ab081a1d444188089027a149c364813302ba20da00fc9cf15c200ec031400b9662002c483826880271f9c5988ac70d9a0c9c08b835d0e060aba005c0cd0046002a002cb27164a000c00280091b52004c0308ee1003e2cac0098b250006001400480271b5201841bf8ecd1cf2333407381f507ae051c67086e9083a06a42a78e8f084215541618ee10ab60cec7858d53016224740b686430f5a08140158f6102ca082402188e91b7e044200fcf9900023dd4013837f1d9a39e466680e703ea0f5c0a38ce10dd210740d4854f1d1e2cac21085550586156c7858d53016224740b6864300a6082402188e91b7e0442002cb27000600b419d8b2516560a9c00f8b2502920a9c4e0802d0c42297c3f384d7021a048c2a4823f048e08b41da85af000a10043de869b0331007e0008b3115c2273c4e0833b000618845958a5f0fce16ac03181970d3626a44cf834f08021dec1da83b31246185c11f85e9021e1ffc35d401986ba040a009c05b00072cbc001803f00aa2c9c0008b311646004c01f8019003d01560248b271656004c4cb8b2314be16ac3af88e5024a025a00fcb2b132e297c43281e314e2112c061889d02bd006600c803f00262c8c59483130b82152417d84d50c462cac52f841713761d440c286b7003e16bc0ab873f04e500fe592803f164e2cac59185ab14be004c43280d70896265c17580011662273c59481490c460a9c3af809b00c61a4c56b8add03d22bac084403f964e2c9426b8b290292004c3118b2b132e2c8c52f85ab054e1d7c36c809b0556246443280c301e61b241ad83050fb900ce5958a5f1056105200fc34505ed00665958013132e2c8c52f85ab00022cc443289b501660494597803300062cbc00c8b2b1646004c597833b1652297c20b875109aa0c4c17b801f164a083439a81850e7e09d40ab8b26803300640244033939e2b8442480331662273c59585ab14be219406b84171202265c51e89e707a62bac578898b06ee1fcc00e4033945a28cc1c0862300c6264439a8098803f2ca40a480d91279004e6f58e79199a039c0018da903ce0c1c0ba8d5307161c2c46481811b622c8c0008f0b164e36fc0138dc709123a0c1f3811b165e018476680690196007c009804900863b5467081270dd20ef43168325025a))) (q (ReplayFast.packedGroup 6 0x2c940118f610ac22cac73c84210cbe005c00d8d5311da07bc1928004802f00fc0008b27002e00f44018041068a2cbc4b28b2509ae04340118085081e01445938001007e01041a28b2f0632259416a824d007a200c592810d02de0902028c39300a61d4402f85490086125451f899a809700e400f802d1d9a044c00a8007024d005e01c802d007600fc000803d10062c9401180bb1bd233841ac817505e2000c766804f119200bc0898049002d01060008b27007e2cbc05a803d10062c9449480b9070a1734020896509ae0d542308b2b02c620340284041807600e400f803f000200b44018b25004602ec6f48ce106b205d417880031d9a013c464802f0226012400a8007024d008e0008b27017202d459780231289005e01c801f005a3d842b08ecd022600243d68017002500ce01d801f005a3d84766835902ea051c027800b06fe3b843788561165e05b400487ad002600c40198006807b000405d8055164500ce013803b164e00046df8d53014e182c01788e91bd21ae401e4025964600fc538804b008a00944018b2b00aa00fc000802d081e02ec3e580330081012e0008b27007e200c02286b900a9011601f86f3164500fe5978019164e000459481c701761f3c0088156804f009c593403b9b520036016800c80733a3c016c01900022cbc0254023805a000200fcf0b00332cbc00f8b270002006459481c705121ae405d83ab04f22c8c0b78038803f219459540059d9a1d5c002801e802f001c01840118002004400b83190e39006601d8023164a2c8c59586b500b200640478b308047000401f8b2e803b008c00e8045024d016e00c823280b3006402d405780320cda02ac01900b1014e00c8054809b006402940478032011a021c019008500ee00c80fc80570c940a2401f828a004e0ad80cf0076004a00ccb2706a6150c02640159ec21eb40f68f751ec20ccc015400d964e2cbc006806100c62ca400a8b2516461f8402e821100ad00360318b29002a2c9459187e100ba019c74780631bd2354c0bb80151ad22c94591846b01d61204464817f015e23fc7b08b2f165610840c18555003e3c2c00c844d1eea01941998e7900190066591805d068e018c5948015164a1f8400c805680cf084402b400d8cbe003202ec015164a2c8c0318b290c761bcc59580010c6a18c45e985c103f61a62024cecd06fe0172017cb271b7e067a016c34500910036766800c8057159c0158012803315e4000802d1651004e0178019002500960128b2480cb1dac595402f805e0682031c02d000100be097802f02290036017800c803300bc00c4061805e22aa02dc223166101662b18b3080ab1f64598405388f62cc2026c02f0671011e1658b308087273c5984037964e01e40218572805f2cbc0178b26801f003c0088036805f00041a3802f00f20c34098845508ae00de18d8186805f00bc01b8b2304562c9201bc0370001007e00f8000807f2c9c35c8b23009a2ca41258b2a806f013459386b916522bdc03c86231646150c0e6803705fe0d7c01f8b270d722ca402682fd165500fe2078085026200fc0238266806f2c9c02686b916522aa43c08aa70efe00dc17e8b2a806f0d4c03c803702621d4409f84f280a32c8c3f38100809b195c59340478172011a01fc51f067e0e3a01cc039007d00be5978001017600bc048809d0b6e0d4c02683b707de1dec059404d80a601440a4804d1649014601785b7013a02440008053072e05240288b2480a7000414480bb087e019c0ec40518c96188421f8219082100be000802f164a1ae4593402f9646000405d802f009b05bc4018284805f000401681d5051202ec1a387d1081e223c0b184e30b8200bc00083ab14e2170405d8347081e138c41f82b5165500be026809f0b9e03540ec8761164e188c017843e809b15f433b813d0daa082a021cb27017607ec0a886b9164a07443e7840f02aa010c31887d5108a0eac2d486ee80872c9453880bb03f605440e887cf081e0eac02180331655010e59280430de62c8a001c70b0005005600a800080970cec33f404985b20db2023c31b029a012a01bc40f026d005601680151651003647387570019007e01b8b26801b0034093801e806f2cbc19f8037061a115422b8194806f00dc2a181cd011500de0168b29002a2c945958037052e195a022c1130892239a01ecd69007a2c9200fc5610f5a159c4308019003e04540d0402f80e200bc01a4043964a200c06440418b8207ec3f6878480671dec43282d0805b00cc5958b230fc22c8c01680db164900ce0198b31087e2cbc0a98b2700662cc40ef820f00f20da2019c0bb164e00cc144807280672cbc593803302a2054c05d8071108500ce593803301760a240394033965e0eac3878b2b164e2c8c432802d164a29c405d8095138e009446a803311b500167668757000900fe4dd8b250b822354377883f0d5609740d280c4807b2c8c6a980fa80770ccc00f403794e21e1a019c0a312e100c6770837f116900b659786b9164d00ae430801e800b1454093800480533a3c0ce402588162f0c0c640238eae2454135400d86fe003200fcf8f1269007674283e680333e6408c40139f320502006c3f10ab9002e0f981d6800723240e181d68003000c00081cd164d0026770837f0c85000e0048b251656000c0d640098006000459381c71652) (q (ReplayFast.packedGroup 4 0x444948dbf029e33841ac8175009e00246f488c900163b340b68049081e0b442b9833b001e0e140dd8033002a00141d983b50ef207fc1214013807600b40008003081e2cac670835902ea013c0048de911920cec27185c1059200ca004c01900020cec59780370069001600c800100060214207833b03f206ea001c001007600fc042840f165e02ec6f48ce1000a005c4b2800900822c946b584d700b6010c5918d530df21bec01888ed008e015c029800303de006c0108266800700b401d80010072007c0028041164a008c7b080bb1bd233841ac817505e2000c766870b119200f408980490ac200e4016801f116e00a400e87ad0056004a020c03f0de62c8a018c3f3125500260008ce105e202ec6f4803d007e00e400f802d000200ec0028b230de6338476680bb1bd20d640ba800306fe3b843788b2500463d842b0870b1192044c00487ad0026001c018403d807600ba00bc01f007600e40168001017637a4670800505e2011400b8ecd06b205d438588c902262c940118003009200540038126802f00ec0174005807600e40168001007e33841ac8175017637a4766803d10062c9402782f11192000c01781130092008c0258039007600b400f803f000202ec6f48ce106b205d401e88031ad60bc40018ecd009e232401781130092) (ReplayFast.packedGroup 2 0x1646252c002801900022c9c006802d007e2cbc03c8003081e0b442b9877b0676003c00883850012138c042843d10ee2c8c592873511aa1bcc01288030099001601d802d19c20d640ba804f001237a44648ecd02da004c59282f1005e001c093802d0076009c00c8001003e2c9c59780790006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00000800000400000a00000000400000008a010000020100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00000800000400000a00000000400000008a010000020100040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000800000400000a00000000400000008a010000020100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 76, 85, 87, 91, 122, 157, 159, 182, 207, 229, 231, 234] 0x4a00000800000400000a00000000400000008a010000020100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
