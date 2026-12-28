import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822e45b899)) (.fork (leaf 0xf21642b819) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44888d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be344678c7)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac31843) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21dc33857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae15429843) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61dc39833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d236464889)) (.fork (leaf 0x1ce19c23827) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e638c69873)) (.fork (leaf 0x17e27c4d88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc59893) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x11318f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13a2544681d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43b859) (leaf 0x107607262))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde19c27847)) (.fork (leaf 0x1822c457831) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842f859) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d439835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622b44682d) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722dc53897) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x109159) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e27c4788b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1ac3382f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1181c5)) (.fork (leaf 0xea1b434865) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x114a27)) (.fork (leaf 0x1762744d88b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc568a9) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16a2744c895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d63346584b)) (.fork (leaf 0x1d21c434865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23746689d)) (.fork (leaf 0x18624c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc21742d81d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16228448889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c66891)) (.fork (leaf 0x10c16f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x72064)) (.fork (leaf 0x1d22e454889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc33863) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43a85d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbe16c2b853)) (.fork (leaf 0x16e2d459893) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac32863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc758af)) (.fork (leaf 0x13225c4a889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x17e2c4578ab) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13a2444688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1722dc5a8b3)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be3446784f)) (.fork (leaf 0xe21bc3384f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1131a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219431845) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33857) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2d857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d638c6586b)) (.fork (leaf 0x16a2744a893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19e3346588b)) (.fork (leaf 0xd219c32849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6565234))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10114b) (leaf 0x87)) (.fork (leaf 0x1722a452889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xde1a433827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e434859) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xde1ac2784b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619c32863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b2354698c5)) (.fork (leaf 0xea1cc2a835) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2b44682d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3446688d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844f891) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1da3ac568ab)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xbe16c2981b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744d895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c698c7)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xba15426845)) (.fork (leaf 0x1822c4578a9) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a815) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2b45582d) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d84d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1a625449883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1a233c64851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4b81f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631c61883)) (.fork (leaf 0xe619431823) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x15a29416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2344580d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ba354668c5)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2744680d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1a432863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1822f45a89d)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16a2644a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233464851)) (.fork (leaf 0x1e61cc31833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e334658c3)) (.fork (leaf 0xe21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e634c59873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043c871) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1101e9)) (.fork (leaf 0x14224447889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x85)) (.fork (leaf 0x1722a453889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1bc34867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021e43a869) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba16c2684b)) (.fork (leaf 0x1622bc48831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021842e851) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x10f1d3)) (.fork (leaf 0xea1cc32835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1822844f899) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15623445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722dc4b837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe1742d81b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e23c4580f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4578ad) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1141bd)) (.fork (leaf 0xbe16c2781f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xda1341680d)) (.fork (leaf 0x1622b45588d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a432849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ba3546689d)) (.fork (leaf 0x13224444809) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d452895) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfa1742d855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c437869) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc568ab) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4b88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021f42e83d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba15422815) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a631461883)) (.fork (leaf 0xd619431823) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722644b889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d42a835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2fc588af) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f22e45b839)) (.fork (leaf 0x1b21e42c855) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xda19431845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d81b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x7a0ec1a833)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e234466851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b23544c859)) (.fork (leaf 0x18622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f62ec5989b)) (.fork (leaf 0xc21742d855) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16224446889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344678cd)) (.fork (leaf 0x108a0f) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x6704e)) (.fork (leaf 0x1722c454889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1101c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x102a03) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb215c2a853)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045e8b9)) (.fork (leaf 0xce19431843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235469855)) (.fork (leaf 0xf21d432835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1962ac45883) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de3ac578ab)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xb614c2581b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a473869)) (.fork (leaf 0x19e27c4780f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ae34c63897)) (.fork (leaf 0x10c177) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea1942a845)) (.fork (leaf 0x1622bc54831) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e2644b893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635469853)) (.fork (leaf 0xfa1d439865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b45282d) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61bc35863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19226444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742d84d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1a625c49883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234467891)) (.fork (leaf 0xee1cc31833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12581a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3783f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d459893) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c31843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22644a889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea35462855)) (.fork (leaf 0xf21dc39857) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43282d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1de39c678c7)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45b839)) (.fork (leaf 0x1b21e42c857) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc2b837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13a2644a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61cc31853) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e638c59873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043e841) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x12223c46889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5)) (.fork (leaf 0x1622a453889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17a2744a81d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b839) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee19c2b847)) (.fork (leaf 0x1e22c457891) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842e859) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xea1cc32855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2c45682d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c237c6789f)) (.fork (leaf 0x13623445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d454839)) (.fork (leaf 0xbe1742d84b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e324638c3)) (.fork (leaf 0xea19422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c4778b1)) (.fork (leaf 0x17627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0x131832))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc56891) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x10f1bd)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21e434865) (leaf 0x12681c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2e45a835) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a228448889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c43786d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x79072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14227c4d897) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43685d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x18e31461883)) (.fork (leaf 0xd619431843) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422644b889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d432835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1822844e891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc5a8b3)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1171a5) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa33462845)) (.fork (leaf 0xea1b432863) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x720dc1a833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234466891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e3346584b)) (.fork (leaf 0xd219c32829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646a859)) (.fork (leaf 0x14622c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec59893) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14224446889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c668c9)) (.fork (leaf 0x10716f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10914b) (leaf 0x5702e)) (.fork (leaf 0x1d22a452889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10d1c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1101b1) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x118a2f)) (.fork (leaf 0xe619c32863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235469895)) (.fork (leaf 0xf21d432855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2f45682d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b435865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec578ab)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xbe16c2581b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e27c4780f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be35c69857)) (.fork (leaf 0x106a0b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda19426845)) (.fork (leaf 0x1e22c4578a9) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xbe15c2781f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2644b893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635469893)) (.fork (leaf 0xf21d439835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d61b43582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4e899) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3746689d)) (.fork (leaf 0x15226444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722d44a835) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d89d)) (.fork (leaf 0xba16c2681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13625c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234467891)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12c828))) (.fork (.fork (leaf 0xda17426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a632c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea35462895)) (.fork (leaf 0x1ea1d432835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xea1941a825)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x128820))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1be35c678c7)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc54839)) (.fork (leaf 0xc21642a819) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2444788b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e4748b9)) (.fork (leaf 0x10e1a5) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0xea1a432863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1822f45689d)) (.fork (leaf 0x10915d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2644a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234466891)) (.fork (leaf 0x1e61cc29833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21a433865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235464859)) (.fork (leaf 0x20220430841) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f63bc768eb)) (.fork (leaf 0x16224447889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x7)) (.fork (leaf 0x1d22a453889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce33c63847)) (.fork (leaf 0xde1a433847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63d479873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021e43a859) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c457831) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2b45282d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12781e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1141f5)) (.fork (leaf 0x1c22844f899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623c45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1622bc568ab)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d44c839)) (.fork (leaf 0xba16c2581b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4d81b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x105603262))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x20230440841)) (.fork (leaf 0x1622bc56831) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b45582d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21a432829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ba3546685d)) (.fork (leaf 0x15224444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722d452835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63bc758cb)) (.fork (leaf 0x340580a012223846010) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c437831) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1be2844f897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd219c32863)) (.fork (leaf 0x1762d459893) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19631c61883)) (.fork (leaf 0xe619431843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b22644b889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1942a835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda19416825)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227448821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45a899)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac3384f) (leaf 0x129822))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x10f1c5)) (.fork (leaf 0xca18c22825) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762744d893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33857) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1aa25449815) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a432829) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2e45a895) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc21742d84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a224446889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0x10a16f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x6a054)) (.fork (leaf 0x1d22c454889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19231c62889)) (.fork (leaf 0xee1bc33863) (leaf 0x124818))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63dc79873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104a07) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xba16c2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045c8b1)) (.fork (leaf 0xce19431823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d42a835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da374668c5)) (.fork (leaf 0xe21b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1f63ac5d8ab)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11a804))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c64869)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2844e81d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x1822c457891) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17e2ec5789f)) (.fork (leaf 0x10aa13) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xea1541a815)) (.fork (leaf 0x17a2c45682d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da374668cb)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f89d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc39863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12589a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc59873)) (.fork (leaf 0x1be27c4d897) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc598a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c634c61883)) (.fork (leaf 0xe619c31823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1722844c889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc39837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x15e29c4782f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43282d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cfa1d8c6a717ba1a921d7c49b173a12721d6c9d513ba2cbc1d5c37f084d0ea63e18af70fcd0da61b48b2c874f1f0c599412182422cc2137c29d04dd0e9644388f4861f0c3c1848226811b2cc424b849f011a132411643a395f21f9a1d0c71d04550e7e11b87010e7a1bea1cec3f307de08b21cdc1ab16550e564908bfd12490e464fc89fb04550e3e498892b045d0e264d689b1045d0e0e4a8895504550dd64918b2c86e70e2c1c3822686df0c4c161436d86da0dbc11643639faa3f9215bc2b71c5d0d7615b8e2c86af0adc7154347856e38a21a1c2b71c4d095612a8d46867b09546a2433b84aa350a199c2551a810cc612a8d3e85030a0469c432b850234da183c2811a690c161408d3286070a0469842918522346a180c2911a310bfe1488d1685fb0a4468a42fb8522344a17cc00b1a150bde1518cb885e70a8c65b42ef854632d2175c2a319650b760a28c9685330a6464342db8532321214dc29b18f10aa614d8c7684ff31a4154827f18b50b461548c5685972ca430f40a19646028202fcb2700bd0b264528a04858b2574228841e858710cc21042c1872e089a15fc2f106c10af637486eb167d0aee7208e430573229c1798b2c856f388c0008e24856b1fd43fb87f90ff608bc159c94712962cfa158c1a716550a864fe89ff04550a566478c91013f196404f8b2e8523343c11b8d10850334b43908d2e84bb34745bc8d1e84b735240af8d4a84ab34ec11d8d3c828f33f467d8b7119a503e607c8ce68017002c67b8ce704a6002c14682a319ee051c6548cb91996002c151814519ee051c67c8cdf19c2334c6638cb70562329a129ccbd16de32fa0a3cce7193e2d8c650400b8566051c1518cbb051a32b41508c9d0532323412d825504ba0a04148825300163f8c7f08c1c8017002c615425384a630e2148c29118850a061408c5084bb0974630425584aa31c212dc29518fd051e151828d028a0a6414d8ccf19a232fc65c8ca91956328464c8c8718f20ad413f825b18b2316c62a8c49028e311a15acc690d7a3192159c2a3051a05146718ce519a60aac6658cb919560ac664b8c8f16ba3242155ccd3197a2da465f42a9855231141188c468553096c62442a3995e08e4658428d828a0a8464d414585460aa4146827f04b631ac6368c6518b2316c62a8c49028a311a154c29b18f50a8e14c8c8885430a8414d829518f90a8614c8c8a853731cc0018c74853332041198c82852b09541468c6e84ab097412a8c5e84bb0a0412e8c4e85030a441408c4085230a4414a8fe11fbe306a14ac00b18510a461298c36851b095413f8c5c84ab097412a8c4c84bb0a0412e8c3e85030a041468fdf1fba3062146c00b184d0a061298c3484ff095412d8c4a84ab097412a8c3c84bb097413f8fdd1fb6305a13fc00b184909761298c3284b7095461d825b04ba3f647eb8c1284bb002c610425b84a630ba12ac25504b63f6c7ec8c1484b7002c61142559862094e5938c2c80172c8c60f400980122f0c005425180122f04005424580122efc005423f80122ef4005423d80122ed4005400780122e5c0054005800a2d3c003423b800a2d340034239800a2d2c0034003800a2d24003400180022d1c001423780022d14001423380022d0c001423180022d04001422f96522c9459d422d964e2c8c59c422b964a2ca459b422796462c9c59a422580162c8400442239636002a110cb050015087e581800a843b2a54005421b9182001a108c8bf000d07e645d800683ef22dc00341f5916a001a0f9c8b1000d07c643f800283db21e400141eb90da002a0f4c731000d0796396800683bf1cac00341dd8e52001a0ebc727000d0756392800683a71be400141cd8d06001a0e1c67f000d06fe33e8006834b19ec00341a38cf2001a0d0c675000d06763398006833719c400341998c7e000a0c9c63900050606319800682ff18c4003417d8c5e001a0bbc629000d05d62f6800282e717a400141578bce000a0a4c5e50005051e2f18002828b17840014143800e17740024141800e176c002413f800e1764002413d800e175c002413b800e175400241398006174c00041378006174400041358006173c000413380061734000412f8006172c00041258006172400041118b7e0022086c5bd0011042e2da8008821316cc00441078b560022082c5a90011040e2d2800881ff168400440f18b3e0022077c537001103b629a800881d7118400440e5860a001206cc3030009032e1808004818b0bf400240c385f20012060c2c5000102fe1618000817b0b0400040bb857e000205cc2bb000102de15b8008816b0acc00440ad82920012053c1470009025e0a28004811b050c002408b82820012043c13f0009021609e80048107043400040818212000203fc105000101f6081800080f7030c0024077817e001203ac0bd000901ce05d800480e302e4002406f816e0012036c0b5000901ae042800080d301f4000406780ee0012032c07500090186039800480ab01c4002404f80de0012016c069000900ae0168000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x111a22cc00908b117765328a6d14b50a9e43382a68b6f0f945d183e689ef0fa45b083e288731aa45e986ae84d7099c5c2826a84a310e412884f70b6d052e11d84cb025206cc08d814a8bb7061c5ba8188875f0ebc59845d9800e21c21dfc3bf165d175e00088808bab08fc54c45d3923a2cb22e8c2510b6d173e11c86848b9b262c59745cb80020b1a2e4c0030c6d171e11e89ee872b0e5459645c5924e2cb22e1c9211659125e24b8b308b8308dc08743bd877a2cba1e0c3c1165d0f0e1e18b2e878f0f1c5974467847a119a1e2c3c5165d16fe1198088805f08c401741ad835a2caa24fc49f1661125624a8b308937126c598449989322cc224ec49d166106a60d48b2a80f3000c03c45bd846e1bea2ddc25116390dae1b58b2c86c30d8459645b995962cca2d3cacf1665146e0048b1e87db2b1c599432195a22cca17fcacd16650bbe5648b32853708cc320425380121702066c2ff019a341467d86e319f903362d382ef19ce094c1778ce70b4e033414d8cd919820bac2ae829505b60aa42be82d118a62d4c62a425399a6335c129829a819b32f40668cbe83833b9c28d8ee8837b0f941ce83f107da06f40e08b3c86330c64190822681bb2ccc57b87c30a81036e06e80db044d16d65958127036606c2050c09f01410f261bf839d079116ce23a82268b6327044e48b3e8b5729746018a548afb15f463342ef85de33ba207c40f1f5116a62078fa68b4f0bbc6784295852a324a2aec55d1945069e07081e3034d084e1098b7b042d04767c18a7d1f0902b608e80ad04290dc674a83711d2d069e119838b034d16966e687fd1b9d168e77389b31dd116866e688031b9d167e70488671c0d166e6ed8dcd172a373a2cbce9512663a5a2cac9c3167d01fe20f8b67085101f603f807d05611636597839d0b172cbc1bf8433078d155e1c78557045d06be0d78b2a8b132b6c56b8b3e8b0f0dfc2124585884a2e9420f457f96620b5c2bb8496889710b422584288817057413b826c874719b41d1437d8a2e054c2744367919e17ec47a42f98e7a1d0c11542f384fa099a16ec66d0d990aae0ae82668547102c4d98b2e85230d9c596428d8ea21d4c1154281846217ba12ecb31098e0eba12ac7170fee1faa0a2c3f107da2cf207cce9506fa3a5a005c25d0afe095414082991a560a4417982dd0016051414682a31a1633ec6868cbd055603e465f8cfd0d32324207ccc97195603e465f8cfd0d66328207cccb9194e32dc6668cdf01f233ca16ec2dd198e0be40a38cda85e70be40a382f319be33d40058d0c8aff096c6aa425d9ace35942bf825d1aad15fe14c8d2706560cf4180c25b1aa50a66180857f05de33d414c82f319c115fe68482ef19de339c6838cfd16e633ea177c29919ba336c155829b84fe330a14cc27f05ba332213fc2ef0afe161414c829b0afa09fa2c2c295192915fe2ae8ca48afb15f4631861d18c915f65968b2b18ca0174631456f9c2a001c70b45699c9e001472845679cba159c72e831f1cbd159e59688cb1cbd159678b845d1e31158e7bc8a6b1ef5103e598840f166515867e282511f8d0bde7e680091f9d0bce16e8ccd05ee15741468ca885bb0bcc2b0829505b915862ae8ca6811b2cc4234808c80a32cac0db80510735157e6e6824d1b9d157664f866f194106ae7478ea31d4a3a5474b8e89175639fa021c6051646010a0d3c0950111021659581a7010a06aa2adc239045915661738319058d155e44488fc8aab274c4e78b3e8aa71fe43fb838e8aa3000418882cd058d153e52e8c0514ad153650f8a0e89a33d742688f5e8a971a242fa85ee8a93256c32586408a8f1a1c344822a8a8b198436781c30fd902ae055822c8a873b9c774848d13962cba2a0cb33158e302456742c187260b0229fcb3315ea27c4563419d8da2067429ec6dd045d14ee0a981190366062a29cc8d311aa08aa29bcb3109ea11cc24b44c9966211b424c80d38992132c11640cf819e034c1134535928a253c117419d8da206743664533938e2734117452f82360eba295cb310996046c24d4521810a08b2207cfa31f4a103c56f8b2e8a3726f44dc822e8a3323344fe8a568a2715dc1df450996fa06b2282c809167d115e44d84571426286459f4503876e2b1a277c9f513e608aa1b2c365165913b66c18d98848337341208dce89d71b7c370847089b719843f644cf979a1b5a266c4d3167912f657b87170fce1fbc33381e9097912fe59581b116fe0e6a25ecaf7072212b65048bfd1419120e4a0848289433e3411f8f8e89232c4458f448f9722099a246cee707ea3ba2243cf5d1ebe287c510822e89071b844f7448195962fdc568447f88462ebc20f447d9d723b3a23dcf23047a3c9223bcfaf08ed11e6596851706c909161228fb888ef09147db443d887a2cba22ec9ed08ba2cb2238caef15d22cfa235c1f9042223ca232c269171a099216cc2d91661118e0f48a1088c327c422fcaf70e2e281222ccb1115de218458f4457940e303c50544478d0e1902222c9dd084110f61e18b9d078910be52d8c1114b110467ae84cd1ebd103e7d185791f490fae47a8c0111e50f864dd8b3e848b3ecc1228fb487bb1f2c3e4822a87b70e4456343b792c20eda1eacb0f163d0f4e3668bdd0d9d0f363e387c504550ee65d88420876f257c11541b183622caa1d9c92d125e) (ReplayFast.packedGroup 6 0x1dc6117855711121dbe5e488fa8edb1fdc385476b845e0e2444c89a88ed31fec59f47659d961d8e76f8ef282a301640a840ed81da2cf23b0cb2d071e08bc44c85c48ebb10dc210474f85f2295a3a6c64f1e6e1cec3a5cf450e933d547b2474782d22caa3a2c8a514f21712151c2a304591cee3058565048a183c180847706791ce62628b3c8e6f1fe411747358ff2173a399c29f16791cc62128ba708411cbe6d68dc08c031804396ca690e5723dc5fc88f88c9b193414d47298ff219943f64727800208aa392c0d7086e1092391c88704551c7e2f982808e3707a40eb87ee82fb23d40be88fc8e3317fc36e86ac8e2b0e2411788890b991c4e27a837c8cd319a414d470d93aa180c32b88490d4d15ee2bd8b3081a3034406a82268e171c5c3f7470993fa0a8414682808e0f29bc382ca6314bd1c0e0c38b7703191c0659782d507de0f1a37fc16f02e20b0237dc38f100a07c237cc5f7050105660ac82268def17f421c46f1852e09c22fdc5fb05011bae237846d044d1ba6089812d0b811b660d081c30da51b3632986db0d551b1e117838f11361712362c74110711b0633087f90d7b1fc45f287ec8d6711a45984509965614241cd40358626035401a45b388e616ca358cb31023e140416b857f176e12520a8c03301aa054401746a385da172a350c11b03151a7e597811f013a0a1421e868503151a6616785ca8d0b06cc0db839c8d0704ac2e046818a02047c33fc1831702061233ec1b3036e08b233dcb2f0af619e604e83be8a9f1d04534854e8af315e45984677807606dc0c44035806a05b401744438886275c597467586460c9411341f187661ffc1c741ed83e207b450246739de63bd42468edb1d7a3b1a338cf3f1ea5197e79f8f4e868f3ccc78783468c433bac77e434386863b7230ccec31db918267618ed68be33a6c75845ef85763a122f6ce6f1d0915be7378e8a8acf15bc2b345eb9ba6379a2f4cdd31bd9179e2968dbc8bcb36a46de45af9b52370a198c3311b31096e12d8d748b5b356c6ba459f84b635ba2b4cd5b1add0d0e1a186091d890d0e18285f11d650c1616d859f1d390b6e15d85691d0d0aee15d82db060a0d0c71c42bb857639c216dc5ad05b617bc6ff45ad8ac617b46f445638ac217ac6ea45618a5a17a46df452d8a5a179c6d5452d866217946cd433186060cc46c2430384b60c0c6b8425b85f6096c6ae448393a208f4241444792c2192411987bd0cd2111a250ca910c410abe58c87aa855b0abc156404b855e012a024c52d0091018e2d78062808b16b4022427f84fe1862154c27f19d60aa42b18d0285f709fc17d856119d9103e250840e8c231284308460b8c16184232dcf5b1ed519667ac8f6a8cab3d6c7b4464f9eb23da2323cf391e95191679c8f488c833c1c1ae463f9dca3be231ecee31df118ee7728ef68c733b8c77b46379d723b4231acebb1d9d18ce7488ea68c633a4c753462f9d263aa2316c33b1cf50ade6f982b68c5737d415b46299b96377a313cdc91bbd18966e58de08c4736846da461f9b4636da005c00b1b21186e0058d8e8c3333ac17d427f8c3209fc66246199982336217bcfbd05ed0cf67dd82f686573ef47e043019f763f02066c0cd1af10b460668d76801703340058d7a85330b446af40cd8c320c0419e832b019a0a64694461985a2358a30bc2d11ac10bde7df82f6848b3ec4122440f9f42103a308cf9f081d16a67ce85a88c1f3e6c2d444a19eee1282305cf75094115f67b9857c8acb3dc42be455d9ede15721aecf1506b90d5e789835688f73c4423d85651e3911ee23d8f288c133abc2f8ce990b3f3a0c2b4c2bb1cd90cee71f833a866738f419943079c760c1a2b3ce3706090aee1a185670ad238d415d8e448ad315a472945678ace398215bce05056d0bf670182fc85d73804175456f9bfa0b6a1a1c5ef068615bc6fd859f1c1515be2b78e188bdf37942f6cdd10bd736ec2f4cda70bcf365c2f2cd81066335b4181c25b1ab10bee68082a884b7158c12d83310606348467f82fa84b7096c6a6456399d215866608cd4852b315414a436398a60a5217bc36305ee15847e542f785ee3f4a1b1c3630ac615847e4456385ee3f42250c4a11f16158c7c044a189423e522bec57d1f12158c7bf457d89423e4a2aec55d1f0e158c7be455d89423e421aec35d0aca3c821aec47b1e590d5e1ab85651e3d0d5e23d8f2a868f0d1c2b28f1a868f11ec793433b86760d1c15d8e4c868f15a472d433b8ace39a2199c33306760aec725433b8ad23962199c5671ccd0c1e183833305763922199c5691cad0c1e2b38e64860b0c1418382bb1c8d0c1e2b48e54860b159c73142b7856e0c142cf8e12860b15bc71042fd86ba0bf42cf8e1085fb15bc70f42eb86ae0bac2cf8e0e85d715bc70e42db868e0b6c2cf8e0c85b715bc70d42d185a20cec0668d25060d0b4612d8d5085530aa4199830505fa348a154c25b1a9d0a56175855d052a0b6c15482d10af9152e17c85390456184c2a5410f846e0594095810e8bc709dc08f82148b2b3b9c77485430b29153644d854c8bc311742124559800215622a4c23708de0454087452f84661a1c2a444cb8462152a1c2cb31099614ba163c001059a11b41634093847a27044f740898466024c1c28088892308dc0b1812d021d0026004849087ab00241ea45df8466))) (q (ReplayFast.packedGroup 6 0x1b9e3738a0c8faf1f5c01981950e050e7e11584ef0e3a0e7a02bc0570faf00cc01747d596662be43ba47d38dba17fc38c87d197a21aa23e7c6df0dc22cfa3e6cb2d13e229e457b889b141e08442e247bf813e195c21e47bd845e18340ce404d8db6198436940318062013401747bb889a2cb422e838f0ee61b1a3dbc51109d1088e4f88af714f21c5c1118a0c8f6b23ec47e860514d60612084cb310932125c08487388f57199c2ef47a79092180c1d847a582d21e7e14e84648f2729ac47b421d94da08745074791908a212c1d9476f859e1dba0fbc8f703ee23d23b8c60502b600ba3b7c2e90b951d5601b802e8e9b19b41e946e783ea2812372c6e70dca2cfa34fc27d02ba09a234dc31b0cf7113403f40a7814e08b22c0c38f0ee1155675a85339d9a3b7c3a644c395ee1db2231c76f11f9104e1bb822c844707a43f7402784f2009a0f8cf570cb61cec0f2cf651ece10447a68f50804f035c013826b1655024e04e81e4804f076459580d7012610843cd80d701261cc45968a790f3e035c049842516621cc4596845d08422ccc11180d71666024c3988b2d0f3e1094228844f08922cc422e842103e229a42c081d50cce07840f186750a661d0c17c82a100021e1401387a5165e19ec04e82d90c0603dc2eb88f907d62dc4481869b0da107c60a0814f04d20a4c22e8af70f26118c01f80270af61e1405c867b15b22b54209872b03e21c2a231c7030372065c0c8811f030a13fc59e84c313e21c5c15c84630fdd130e4f887170fde07a426184ac84471a7c53485810f26088c59980d70126109422e8731165a1e4c534879f08422b6456a81e103c619d429987910e561d542aa4223965e19ec16c860307d623e4111838f0f2219843d5469f81ae1cc40a7826905261094227842115ee1a7c22e8b2d0f2615ec0a78ad915aa104c2aa81bb0e0600fc3cc469f965e1a7c04e84fd09fe1e9a3d5c8090fd91e9e0a2843c8f331cac3c8c38f0766198440087ec8aab2cb422e87910ee6171436386610fce1fb450188010baa15543cc4791871e1e441d9866103d61fb23d2c8a101791e8e6e688071b9d160654d8a9d14be0c8c192878489871ce42c084c28f43065c38145718ae217423cfcb3315ee1dd23cecec709b73b6c77742a9871e154c26d427f8cce1f9a0a3c27f028e0aa23cdc31506221e123c8c38f07661b943c7c8010bb10cb6196832f03091e267398e888f032cbc04c83f308791dde6be81bb1afd101677384051dd11d16116867d00721c0a2e6c7451659024e06b85cd03b2024a2e6c27904d62caa2bccf411ea1110e405822e847f2cc453587948127024c06b827904d62caa082cdc101e336946d640938126035c226841f063a0c5c3c2409396662cb411f809314f22cac21b8b2f166210ec5968931023e15ec13c84430862035c13587810efe0a7c30685c306ea117420f841302fa222c24b849909fa1e2408280f10af1024e13c80d7012609ac595457985720fa2299c77714b108fe599877515ee2cca0f2c11f041d07364988600812710ec2218437165e2cb459980d70126117420f81cd0a6609e40f081e30af619d42098579086e2cbc5968a7915aa2b640a08b2d13d6278c38b87ef0ffe07940f481f1047d15e62ab8a79165610dc597827916622b5456c843b08862cb40a78bcd13d6278c33087ed0fce200459f83b311ee0dd401f878e8a67073429942f5853a09a211fc5d5167d073657b8b3281ff0be437e40bd93fa1e2a049c43b088610dc597843f086215e45968b3301ae073420f809315ee2cca049c53304f207840f1857b082619d40498b2d14f209e42218b2b03aa19bc0a08ad515b22cb43c9814f04d20a7c14980ff03aa199c0a08b2d0f2602f43c28231097a0a8417a85c503e21fbc387879081ff0f7c1f380ff167a08fc38b87ef0ffe07c459f85c313861732049c55714f22cac21b8b2f04f22cc456a8ad9165a1e4c21d8443029e19843f687e7038620041d985c511ee024c01f878f167d1e660e188010766024c59f47979b9a202c6e7478f93e2280c52d85d50eaa06ec38145cd8d6a171a299cb330ee9104e5988a6914d6047c24b80b90f0a00ac013818483bb3b9c2998ee8839b2ccc0e68af7166507363ba81cd165607543338141166610dc597857b16622b5456c8b2d0f26113c21d8443087e10c406b89f114f21c5c1f6814f0fde11940ee81e903e20a4c5068a110b861ce44508613045616f451888fd023e1e3a0e6cb2b165a29e459681cd0cc21b1a0e6cb2d0876053c21b8b2f15aa2b643c9841308a2110c06b87ed0d8e070c2a281cd034a200430e85cd0766222c2e2809305722cfc2e58a630f0a23dc01f802e8f2b047c24e41d58fda07543f3479394fe0f523c8c78b04551e3e44584988f1b29a452b478b910e175a2bccb3315f215e45998b2d13ce2be459687790cda0e2445289a88af32cbc392843707a21dd42bc809d07851e2606b843f167a053c14984648f0f0c7418b82268f0b07840f182268f0718342e14781965a24c456c8ad50efe0a74306866d13ce170c3678a6f14fe0af23bfc27d029e09a23bece3105b238ca3bdce31111638ca39cc4c70e711bf637e85bc8ef32be433683a303aa1fb23bbcaa114b51dd617f8c110b711dce596845d0c1a0e523a6c63f0ce61904781864506ae1d323b4c7f50ed1) (q (ReplayFast.packedGroup 6 0x1d3210bc21516be085a3d2c0df0f49132e17c84ca924b09dc29d48e78af622c2462cdcd048e373a1e2cb2f078a2d7c1e3462984ce2dac13646258c5218946e68dcf1b8a2e546dc41a38d52068c35348b196660bbc5fa832090ef1a4c34a82a08ef7045c248464799ce20d40a34645872621c20c0c18102ee1b5202acb310936062c0c2805501a5185e30b864686bb0d74323430786ba1912175c2eb060d0b461688d8a819b03346c6464790ee191a23dc8771e8d0cee23d8eeb1e010cce199877b067639f243cc3331cf121ae1998e7688f711ec43c43579e0a0d5a3b7c0e111cd149e2938b2a8d8f1b1c59646799666079c43f43198632089c2d988b0870f0c5c1c3876e818f2cbc2bb867880af031c02b478b918a1e2a0b2c16510d502f646680bc8ee711343b946d18d16215c36f86d08dd3053437442ed88da0bb434c439f82720e7a445c4d71115248e2398381059e15622a8c46d07260bb42a845ad8ace16b2490c37f089a0bc41f3491f95ea0c8248eca6903ed246e06f8424922b037c398490f8f720bba486c05906c1241e08f820c92073c0c1ab416782ce00be02c802e91f30a841f648ed91da2cca477c60311e923b64a98add0f661f52473c0e3044d114e229842881ef035c07b48e393e22cca2efc64b0bbd1dd63ba8b328f5f0e7c11545bf81c216fa1cfc135025e1ebc1cf48e18c2e19121bdc37906f62cf246fc303066213b43bb8d6880bb017459548dd9dde236e43c8eff08f523663558bc50d59235e42e883886f73a541bd8e9686f33a5c74a837911a7165c59646219d2a2eac74b437b92660dec59643478c420d1a468c75113ea2952465c8c714d6297a461c18d16aa062a164ca7905910c7e18f88cb1659032e065822c9183083c03a8214917f36e42d28dc11bad22f607086748e9721dc3a548bb835620ba45cc1b7031d22de06b885a916b37346e785a1101a2cfa046cb310aee0b54046459b9bba166c6dc8dc091672cb41488b9f06c922c617383810d3113463d18797045d13367ae8f5f09a21332409cdcd1026373a0e7c27d030d072e0e581cf1679222e26a822d143e222a457c8771e8922b617183e891572e641e14899965e0b5444c48a9857213da453c3e5173e0f8a290c18b10e6148244ccb2f078e2d6c1e0489585aa08b2449c85d0fcd22463dc8add15a5223e3e18af715a5223600183ff0459222e001822e8baf228c2eb4885850a083a441ca6914c101961448882809f019402781889107044c4394881965a165c74f438d886e0e34398487f95ee0fb234fc0d70d3d07464ea89dd165e0dfc21441c99afa35fc0e481d1045914f636d853c8c3b1b445eb86d48163039411640898162022202ec05d0c3a2cb23ffc68d0d551df659884f30afd0b4e16984948ebb047c39fc03707b7056c0c2420796662bdc1ed4205840e081424b473b86e61d722aac6950e7e184c2fd43bd965e0ef45d683be82532cac09481b3035907c611d822e823b2cc408e81f086c704743ff877d1d4a3adc74f855485330d8c6b58b2b1aae1ddc14c8d731b0d14ce08e87ff0efa14ca320c11d0e75185e3ff8640868f1df43ff83468abb04742ae447b8ffe11ea2b3c3630c2d0aee3bd8566852b0d8c3bd829505763a2a183c77b060d158e1b182950ac637b2199c77b066518b63bd862c85a30d8c168487d86c60a6212dc29506c6096a066c36301990b6e1b1877b052a0b6a2f7c29506c61dec2f745e786c60a542f3456186c60a542b04305852a0d8c3bd83051d61167e14a83630b3d21ee14a83630ac6379a198c363052a0cc2181c363052a0c0a17dc363052a0bea0a3c363052a051a296c363052a14b46e146238016188a30fc00b0c3d0d0e1b1877b052a0d0a305c11d0c15103e08e840e8c230474308457d823a15f22b2c11d0ac9191e3be86468c8b1df432243578ffe0d5a1aec7ff1e120d7243cc77d1e6921de3be8f368b77276c2dd42d991160b645974875844e0b0417683de90e7061402a818a90df058c0b38226902f2cbc16b843306fe0efa2fcc0e30b6505be0b78171044d17d62fa85f909ea21ba409c817102608ba438c44d083d21be0ae81848f1722843c5486d92b2256c115486b8a2204b4158403d807a0a143404869965e0dfc1ce843c880337341258dce87f30fe42008b3c90c72c54135431186220c54113485f96661f0c57c83ec8b0f10dc2c3485b84f209aa427cb2f086e10f241eccfd0dc633ea41accbd0d1a32fa3cecb2f1d7e12343ce4831852e09b2049c577012520be7408b2d1d463a94416c3711d1220a67358e72875710dc1d548279d3e3a841b88e6b0bd9208e08e8f5703ca196c30885650ffb091430784770ff920763f48bf10fcd206e53c8a051142206213fc85d0f8209fa40cc811102b0a3452a4811918a2324115474f94d21d3a407c7f9101319843f54805918e296a401c31308760ee61dc84228c3711341bf83de80170d8c30d800b0eee35a2005c2d100151df679789f71e610d8e68e81211a3d0a5614a860506c51dee3bd877d165d1ffe78689dd1e151ff67e182f68e2b1c5459747fb81920a743bf47d782ce09f43eb877e8a1f057428784e88feb00cc27a87f1823e06123f2c0d70eb91f767408e888d4306cc35043a18cc215143f3861307411f6e3c087010459148e291851114bd0b9617283ef09ed) (ReplayFast.packedGroup 6 0x137408f89a503b217d459684e11322137c293839912b62564162841f155614445954aab918e11741118af715530e843dd45f589be21c42fa49a38976268c270827704cd0dbe1bf836e954f0b0420f4871873221c23c8c79111d20ec24efc7b30beb2bdc3ba45598582156225dc0e301c21a3459984dd09b2137c293811f04ee269425d81e70f0a07840008aad0732256c2ac85cb165a0ae44ef89f115ee15045488a4f14a217d225dc9a3081609dc08f80e301c22ccc26e84d909be13842938aa70732256c4ac84bb15522cb45958197033e062c2e08af70a961dbc0978aab0b9517d630985f505012ab657b877495570ae45484aa989ba136426f837d16552a9e4d1840b09b21374599811f134a09dc07184e1154e2cb457b8b2b0eea065c0cf87c70f8a062c2e0854b00021dba553c4dd09b2137c1be8b2a897712ec2a489de954b23643568aa38c0a0612549ca93045d228e4a988a301792a8677383fb1dd12a7e50b8a1d167d2a46548822a8e6f1b9c39b4a9d965a0dd45e685c484eb09d4149826c94eb184c37c4a5384ea0a4c13447e3891a3af23f0c7e30fc228124decf4d1ea226f24f6c7210959183e3078476934b15ec24b49a3966627c458a80dc8c6b268c53a863491bf29d44f6483594a620d446f42b7934629d415b411d94ea0472411ca7510450d8e4d18a7506c514ce53a85328c8329d432045f1934617c214aca53106a269414a4563906a294c2b14637934618da23ec9a308f9096e41a825a85b720d452982da8bdf20d452985ee8bcf20d452985e68ac320d452985608b3f20d42cf487b906a294c43d4331906a294c1984147906a051a276ca5309d914b652988350a59188e52986228017294c0058da11b6d0d0e4d18a53106a26941a1424594ea091223bca7508ed2a6e4d18eb49533294c6cf4a9794a63672141c9a31d6d06d614181b503152a564ea86050d4d2a4e596889b0d8e2f341ba44cf899e1b4a548c4ef0e3a2812547cb2d13ce184c2e94a8d914a283a3fbc45501be107a39bc7f70e6d040e08a85c081b7036c20f40ed893603b424b810309350c1652989a3106a0b6c2f88a7b06091ff653a86110ff92a2e1208db89513001c59e4a879bb236942f2418794d6061a541ca53106a167c3bb84ec8487090c59e471f8c0e1c7a2f4c5e905d52a064f880dc94ff045c4e24a7d823e271253dce7f0c423a0253acfab16023eb230fca531b3e187a2cdcdc70b3529c65998b1513e2169a537c6ab178e1aba123c24b048e08b2532c1551655297608a868294a7364c0f38d94928b3a544a28e969497127c5bd849a82c322bc7aa415982c20562524c5ed148b17ac15d4a438c120d1a51fc89b06e928f61f38b6507d1043e08b810e94732cb428b831b06c128be4ee8428860720d4673883d06050bee41a82fa938336bc6e089c0945721ac7464795966213d43ca4a27919a233c1154a25813e083a17dc83d05f5271e226876f083d24fe598857709ea047c4e785b3093924e633689a88de305a4378481394162ffc50643db80660f6a0f8c3ff138e07c20d5cea303563a5474b893f1ce624e44098a2385d6375c6f54a198f3a236a172c39d05ca0f94054822c942b076413642d384ee2cc408f85e310e6062c460809701a60b4c1164987822a125a03bc3bf00ee0f1a17ec06f07cd0bae4d282ea856f26943128dc7056e376c3168def0c660bf423e886b0c723a344708ea30c9e3adc4c386408577269415d4a13934a0bf2315c9a50c5528464d282b685b7269416d45ef934a17ba182c9a50609281e5988577023e12545db849683e307c411642e185c2172a4fdc9f114f2297a4fac5b309e613a24f7cb0b161e1f3a4f6c47b023a3cf47a049e580ba0ac2038c3e900e20f7a4efc2c1044e19d435149d984ee1bc24ebcaf70e3a1b9a4e9c9d50c061a9a3a5cb3315ba254c2dc46359ce63a3c45d862f1d6e18d476586391dbe2384779864f12061d2c32048bb9d1e22ea4e7c11f04ee1e1404a820e93971a2c41f88389393168c76940f19bb6166c2d280f0938b15dc10749c394d627dc24b493f9d2a24fc74b49c18482375a4dfc4ab1e9926f67b18f3d0cbd26ee7ae8f5f14422682209ce951d2e03e420949b9800a08ba4dbc6470ad126ce74a85351d2d16f638e85bc935f149c26c8a5c935b147c59649ab87320fb24d3c57b0b4d1bce4998bc50d991bb637686f3090d26966fc82891bed03360668d6b1ae5268e75683991d5526867ae888b1ebd149e293899d94f22cb2348c6910df105fe0bf822e933315ec2d34997807e0a140c64995805a06324c8c86710ba11924c7c66f0572269c22d83de8d2b1a4c34a822a931b06e40da8b3c8537192c14d498b94be2fa452a498982d209c24c3cecb1eca3b7c7aa8ef3120622ba49ac37f089a24d24c2cd570b5a361c6c487771ad215a24c1c0d704fa123e2478268926b0c2c49a497f84ee1e1413346f183b21bc24b8c867052e1fb2362cb1510ba1a2c362496f962a0a3442e89658d1620e24b1ceef1de2168c7698608819f09e4067826687c326dc1f044cb8266132a4aec53d0c39185630a861306c1255e30a861306c924ee7b6893b01c2038c2d98b30927b14f436b493b9eda13943e181e704ee099a49bc27901ae099a49ac4330851200e06b88029267194c36d86ac924f3d842be474d93ce)))) (q (q (ReplayFast.packedGroup 6 0x154416087850225128e4fb84a3116215ec24a44a5895e12943e047998a620aea020cb3313e2010458a80dc80831f5c59989f100820a1406b88c716362c3c5858b2b029e22dc3bf8297032e079c433822315ee2cc42dc811f007a2b540c5899714d61e6258dc0410a4e2c6a58ece9f15351f5e59989f10fae2c5406e47d7965a010402b814f1655015e06b844d050a24dc134898303c607843c38b3100fe0b043eb803300ae03bc3814b1b966627c42d5867914ca24da58ccb3315ee0f342a04b178ad213b21e4c09d07910f7e7638eda83973b9c7748aaf08060fec0e5404180822ccc58a89f101b902be05783de89bb275426e4ad194b62fbc52f4acf95a23d7a543c4ed1b5d2a0652f8a6b092d2426673883d0a5916761ae88db11bd166627685e489a70dfc055c39d015507c67738ee9080a07c21bcc45101be1612025ca811665010613b8b2b029e01040ec8b1a80832cac0a787771aae21f4066861f1532334c17d8985152e36cc3128de314223bec76985271eda36e46e280f11bde284c199879f19ce20f441a8daf150e37ac175887906f2231c2cb8acf0c622ccc7cb89f115ee2c5c0f386790b722ab45988f3d0af62b54020811f1df62ccc7cb8b1703c2165c46389d5029e1e7c13b8de31eda1134292835f06b22c340258277029e113408f81e106b22c34463852704b2065c3228703031625fc30282310f26241455c404b88ca1a34071876f05822b7c4848d5710fa033430f8a9919a60bec4c28a971b6618945088db91b8a03c46f78a13066620f467388351b5e2a1c6f582eb10f218c47358e7311760a0c31b8e8f16662bdc7cb87771e9a3b4c0db81b31ad614c415d856f06c63d747af84850162134c0c285990086012c2ce49098e06062c3028793125e242448589ef0c39010673f8e8d1d460a0c31b8b1d1662047c0f089d5029e09dc57986810a021e6c1dc8041092a2c34346893316321eea58ece6b1ce63a2474f8a9b1d9a3b7c31f867311c2240c46f88db0fc617c42f682bb0a6235aa58dc29704d92c6638b8a2109592c5e6ab887d019a187c54c8cd305f6261454b8db30c4a378c5088db91b8a03c46f78a130666053c3cf883d19ce20d46d78a871bd60bac43c85970c62231c4ea877704ee3d347698f6d04da09ac0cb868d1ad62cc479e8531023e1c0c15d8aef0316181473a8e6b12661e4c45d8e8f0ade24c414184870c6e0d8a555c661155514ce2d4847686f3378c66982fb130a2a5c6ab887d019a2a646d98db91b8a03c46f78a131656053c3cf883d19ce20d46d78a871bd60bac43c861f0c4a2844199877704ee3bec7a68ed31eda2cb4740844d1d1a18bc41782830c6e2ccc7cb89f115ee2cc408f837903ce078c0f085b90f0e3cf456e8da5161a39ac6b585310576209c2f68a9b1d9a14cc76f8f5d1ebe18fc33984d711c2240c46f88db0fc617c458885ee86f3047c6ab887d019a187c54c8cd305f6261454b8db30c4a378c5088db91b8a03c46f78a130666053c3cf883d19ce20d46d78a871bd60bac43c8e811d1a18bc41782830c6e2cb4292877704ee3d34769827504da065c577818b1ad639ac27f85310576209c2f68a9b1d9a3b7c31f867312060d7446f88db0fc617c41bc84cd1e7a14ca588c40108252c3657985010e7e0b042144b0985722ae2524ca490be12c1e1a28e6a939b39d474441f1939a07c2582c37f08512c0e74f8a9b1d8d2bce280834503090dde74a83771d2d2bc64138a9a81df043429380ee95df09dc0a788c28bd7268c00284d08a6336e46698ce715c620f443d85eb0b4a369215bcd5710fa033454c82fb130a2a5c6d9859b1bde284c4358e8d0c3e1894508862d0c6611f476982b706c610141ff8e89039239cc2968a228a533b4c6e280f11bde284c4358dc11bae18c47468deb1d460bac1418e730c6e0ab67448362854f36bc54340ef81de02d429482a7055a14c23aec2770eb92bb601b8184950f36e445f8dc1150d2ba676d88dc81570fa41f282e301552b9e6f582ea95cb13b46d78dc081630fa403880b095c7334c673883d0bcd1ff6481864f115e3d547b285650ff92b8676f88db0c7e19cc481835d11bd176e0db80610bb52b7e17385ca95a729ac52f47498e921902568c4d509ae08b23cfc0df0f3d13761c784dc80ab2cc408f80548fc73b2476d89630fc63bba140c6950456184c1404acd93e22c545664acf93e61e2a566c74111052b2e498838895932b0c30449458bde17c44a284d08bdf17bc18285f1158f0dc47354ac5887e1742448c9f1162a2bd44484ac38bda17c22ebc8870bad243e5998add121d2b0629c8a8e8f570f343d54abf800a14f255ecae906412ae657b8a90956f045c2e04a4b95aa1dd22fec5fd0dba10e2441c8c711051b163e186c48a9708c42a547c194962cc2139c29304e609b214dc7c1053512ee25d8b30956b079c3e1827704cd0a6e335829a8f7b117422887bc956715f43fe4ab181c61e12557c405045a0ffe77383ff1dd1209e7408b2d1cea3a2441349e993d2146a3dec04d0f7922367738ee9080a22340ee4aad8c961eaa0fac1f515392aae0a181410a7a1b5c5e6804c924f3d4449349a39b9a091c6e745f597b21b5a089c1130b81137e57f82c889bb1cac2ff855689b3047c4d244bb9346079c59984dd09b2047c4d28aad166612ec4d181e709b2) (q (ReplayFast.packedGroup 6 0x10457f8b3301ae2c7c2328ab510ce065c3bc866d1662047c4cb818b14d6015c59688c7114a279c565872a83032cac0a78181052e28520c0cb2b029e010459988a303021a342a38991156a2c820c0c14f16661e7c336827713e22bfc4ea8527055e09b40f381e303c216e4598811f03d20b2c329897712f6060457f8b3313e209dc0a782af04da079c2dc82cb12f62cc408f8ad50cf22c3c3cf832113aa27841ea85ff0dba067442c86cb167e298c4a585c908d623ca0c0c9a9114a2274596822f089a1e1c2ff8181161a128647d8c0311e511ae0dd88c28597149c59989f1029e23b43cf866d04ee0abc13681e703d22bfc232832113aa1c641ea83890942275438c866d04ee2bfc1c489a9114a2274596853d045e2d5c356861d0b9e20042fb885108d60b2a250c9a916361ffa0f4caff0e2e204c0f487ea88d7128442a43d59bc6355c43e80cd0c3e2a6466982fb130a2a5c6d98625142236e46e280f11bde284c199814f11da1e7c31082a71bd60bac43c87771ad614c415d8e751d1e18bc45d82830c6e3cf45988efb107a339c6d28f971e9a168c7b689e70bde2cb47408827036e2a6c2ad8ecd0c76238432786411eca3d5445789031de63b842dd8ec91cd617b44a242af9bc6334c17d8985152e355c43e80cd153236cc6dc8dc501e237bc509814f11da2ccc3cf8621054e37ac17588791df609dc4f88f970c3e1894508833315fe1ddc7a685a31eda219c6b581970a620aec73a88bb1d1e0a0c3178637033a17bc4c08de31aae21f4066861f1532334c17d8985152e36cc3128a111b8a03c46f78a13066621e473a8e8f0c5e22ec1418637029e23b4599879f1df619b441e8ce704ee2bfc4f883211b4a3e5c4ea87771e9a168c2938f6d0bde1b4c1ea804d0dbe1b8434e8b311e7a121c428811f10a62bbc0c582af1cd629ac2b7887515363b3431d88e10c9e19047b28f55115e240c7798ee11d920c143d184d1116a1ea444e846b043a17524c0c04d16623cf4243811f0e062bbc54a8e6b013e15bc43a8a9b1d9a18ec470864f0c823d947aa88af12063bcc7708ec71d7a29f44c081e70b71067645189f113aa04f409f8719033a192c3038b17079a2c8638e83a28bdf378c6ab887d019a187c54c8cd305f6261454b8db30c4a28446e280f11bde284c19988791cea3a3c31788bb050618dc0a788ed0f3e3bec41e8ce704ee36947cb89d50eee3d342d18f6d13ce2cc45968e81104e047c3818a9b15de18147668e6b126618ec2f684870bde3b247708ef312060d7432786411eca3d5479e88ae962315ec24c4acb959626a22f7c5ef0be2231458849459b72251258fc03d1661285613b8a1495832cb44528ac09637227429e45bb9dc216ec763466382e608aa2fac6630b9d067629e85f503391d263278748962f289c2eb822a929f253c2ad4aa189da16ba190cb0b15b20c822cec9030b392a262b284768ecb0a0c3b2890289b7136c1ab459595422a242ca418983162d440c44a8185121c0a14cc299152d297601f872a8b6316c42e749ad9d422a6a473c3590cf51e8659982a10f41222e2d28dd690972cac6b587770609191e1bf8433084d16ee49a8ebc8b532c2c533884b0b75127e32382fb0ff6334a23bc40f0aba09142d4832b08ee0bda24ccb31093e2ddc24c415b829a2972077c27d02b600cc38180ef04d12206444892b11f521d641385971d3d1f5e27785aa8f432ccc58a890e84ab2f5c12a473f86b211fa393caf7166514a62cb8528849f053c12787a0847708ec20946e98f9e29ba2adcf5d1ebe121c26b84d50ab507d644d81f5141d1a8e393876e8c43334c6ab8ce7107a20d2263c8db08f6208c79e8f40896f11ec7aa40ef832e03ba254ca211115128e6ab8b2b1ad61ddc58b441b9536188444042f381ae0bca20cce891639032e3c2827080ab231c18f867b16590106020805516662c54598811f0196149c595851f165a231c4f884a888072cc42b684c70931032e29389f70946232c06543fb854e09046eb42ad8cfa1c0a02ac055029e2caa057c451015d015613b80410e7e015413381e71662047c15642b79dce3ba41fd840316790ab659984ab11cd02c65968e7f0b2e0ab202ac73f04ee378c0208ed31aae21f40668a990c3e3db45988f3d0822047c59980b101be035c7358ce70c8e334c7cb8985107a2a5c41a8db31b5e18942cd8a111bde18b4509886b0fae2cb473f85971d1a3bec3198ea3050618dc4d6873f1662035c06f87d7165a3bec2cb8e7f0c8e261454b8cd31aae339c41e88351b5e01047cb80b11cd609dc6f18f6d04b235ac02a8a6b16560adc374841908361a8a15bc25910ce2ccc06b88c70d1a275407180e1023e09dc59586e9032e0a5c0c686050e5624cc26e84b715ee27ec38b8875161e2c2c33786fb0fd1015659884111e7a281c08680551d7a100415b49ad84da079c0ec82a71bd60bac7398e8906c626fc473c9f115ee12642bd85b88faf010428f8b2a8d471a8c3b7473f896201020fac21103e914ae01c818c89b327f41e68aad054112a64738a80894f140439f44a59bde284a24dc75d0dd5044e3cd83b8821b26fc25887c0819726b4595406780ce032a05acd87152d02c65988501023e126c25484a7092e15cc295875d0aa21e14252827704da21cc4618113021a02c405a844901d912be25184d88227) (ReplayFast.packedGroup 6 0x3c400586251bc6129419989531da63e5c77d8411049e2cac058862b0a3e39fc13b87771aae21f459981491ad635cc05a8db9019a36cc6e280f1001618946f184a50666254c7698f971df6053c5878b0b149a127c25185ef15ce21e4746862f021a047c13b8551094e05d2086c51f165a165c73f8e6b1ce63a2458e8ea30f523b7c33982830c7e240c1ae8411023e14447b6851d0a163cf43ff88af021a26fc08e84b109fe3d0424c840311b615dc75e8ec71db63bbc774859512d2259c49787b4849f093c735859710d618c474687771aae21f46b58d73016a378c24f8363165a231c7b68f3d05b61ffa1b1c4a30bde2b9a16dc10d14d627ea127c11f04ee053c2a88aef094e065c3c2826c82eb1dbc4bf40b196622ccc4f88af704ee05244ac8b2b029e05d45998b2b0eee355c43e81491ad635cc05a8db9019a36cc6e280f1001618946f184a50666254c76983991f2e3bec0a78b0f161629445268a311eda1e7c24f8ce7094617bc573887901622cac6dc849a816339ac73988bb1d1e18bc141853113e23cf46f187771aae21f46b980b51b7203346d98dc501e212942f78ae710f239ac73988bb001618941998e8f0c5e0a0c0a7879f19ce3d344a98ed307323bec05885971cd62bdc7a689531da63bec6f187771b72355c2d283d315c6195c522856f0b3a0d8c1ac8f5d1ebe21c42a68a21142e1a3429e84dd14de1fe433088450b6102c66d285e505b63bec0a78de311ce0bcc3bf80b10766093c7ae8f5f148a00e426a89a285b7334c41e82bb0ade0b6c3d1879709b914c65968e8101de334c571883d09b23cf40e941758a822c640f3817504da065c4e08ad31301136652285a50575074e7a681d281df035c33d80ef095f0c5c4bf449b829e09dc08f8aef032e09b43cd81e10f3e00f441e85010eee355c5718cd30cee378c43e8d73016a03346d98dc501e2129443c8ce7001618941998ed3095e047c13b814f15de065c136879b03c2140433b8ed31bc616945228e7511763a3c3178283093512be15d8e7511763a3c317828309373bec586845d089a273a1e9c7b3029e0bcc3bf8867049e130c1548a5c85b70c1416d89ad10e90ece735855f130a1ea430e8edf11b618fc3398f4111c2240c457811c83a7157c2f687a91dbe18fc33988e11206237c45788db1eaa187432d85f10a6219020a4cb311656015c28f8b2d0c5614440208b3313ce074c59580570a220104598849b13aa0f4c0a7879f0a3e2cb4463811f1666079c3f187d513fa27fc56c8ad5095e177c26c886510b205241d987928bbf19b43a685df0cc5074e33681d30f8e14ba1e9cb3318222cac02b851f165a144402089e7166218ac1e9866d16661f1c29743d38fc6074e0a7879f0cda09dc136882710ce00041e9817304560f340e983a28fc72cac599851100822be40f384b109561f8a4d2c6eb0582009a02bc4bb00ad126e08f82771656053c2808aef032e12ec13680570082079c0f187d5093626924ecc2bb0bce169452249cf9e7a2cc47a680b11eba3d7c2ad8a2102761b1a3bfc0d70efd1ffe5968e6b0b2e39cc7518283016116767698e6b0b3a157c3ff863c938313d44c0459d9cd6157c4c287a90c3a3b7c339859c930309dc4c045299cfe2cb46dc8e6b0a51260e3f389830fdd26be18b8ade930b2cb473f85971585260e0d0871a9303047c0c5494f882608e44d9494b918e13724a2cb2d1d020dc420c47ab8ca61eaa479c4510b0d12be2578b3091930a143f8471b941a1b9c38d822e918709f40ae87f512fd033e3c280ce85ef15cc5624245848a0bda451c4c3114522fe346828914dd228e36086c7965a0e3c363860d07290d5e7778356913f14f4537489d852e2852449c8791d191d967518764847708ec4d9487b9d022cb473a855f1d1239ac1b88b1c90eb1ea430e8ae0867b2bd4546430186020cf242ac8bf15cd214e0a3856890a33a34418cea30d95209e13b876f04d5197e0a788308abb1eb44e545339e863d447b38565081e091417b85330aba3d847b184111e76197a409ce6b0abd1ffe3d48ede87f736946d685af07f51ff644f80bc8fd73b84779468f95fa27a22afc56f163a26b42cb8e810bd911de7b08476857736942b08a4515160aea14dc68f0535090e6e68dcf0abe090a3f1cb110b711eae11783890b9d1e464728790826f04dc09287aa8f6f005400689ce8d8b2104362477b91921a2453a462b88de07843bd43338c560cca31bca11066518b6315862c865728443164245848a0caa180c24506010a0e14186368f530a0c76646cb85063b2a168c2d1153103360668a988d3b37c4509466b9b122a5a1e4c437079107d60fa8b2c86430c84599464d94f22b3230fc9df1665132e09284ca811b008400e808c8aab11a40a984f50f6d0c9e18f8326821b04347a6446d94d626ba1c3c46d070d0e06464855482cb059459540bd92b202f2176c38105d9017e02e805e8c3b1f8c3ce45ef93820a9a2eac4ef162d158e1468a2714b1015e02b8563162a2cca2e5ca9f1ebd16ee33688928ac7015c0208527166614fc4f888a30f960a342d542df85be172a298ce951d2e03e44a78f6489bf1c7426f446b8cd619321eac14f13b10aee43d82ba85d72b3c7ae42cb942e3d7a157c8e11de61ff20cecdd70bd106062b182ea80af2cac0a781811306060413e8b2b029e))) (q (ReplayFast.packedGroup 6 0x542123c80b048d127e4ac849e8b532b6c2d4468f90ca1a3a2f0c9dd0bc10a8e1518ee6923f247c5994503826604e45998af50a05250e00e801903911c165368704922f1aac1448aa48aff16442c1898c893b0e7451e40a7893a029c0c5427b9662047c280857e84a309ec128442188422cca483c361056202fc040876e91fb02fc1b4436d86da0da6596836916ae0daa17fc2ff166523a659782d70a25239e4da89e109052086598857716620b3c41048df9ec23e5c55948bb8b661c4a2fdc28d0456289c34a85fa915724c42e4489b886a10b44c6488b886a10b439c449985aa1262151cee9080a0a8a053c873014d1f06598809901a61f02442c05307350146595829d00a11c3e59884690e720eba287c4690636143a07fc70f01fd21fe04d820c90f719f4116899507351a46467828d0d2106ae13c81aa90eb2354547440b8f0a102a0fccb2d14f22b020f9c1f303f223f20c1c285023e23245c081828423084452c41a9970206a2174c09b00ef0fcc1e1406780ee019c1e342c785d20b1a428c7690f5a1af23c6c7410f191abe21c86af0d52027c4ee83be8d0707640b181170d050fee44583fa8f231e4457344ad9de2236a10fc4ad140a087c5398b3e908b0a24420809502b221ca419c72104fd1e8e0a987a2904f261c598481d90ba2072410cb31023e14da278cf4d1e863d444de8f671511110622085ee8423303452b41f383e6084450442b589e2250415a44c78d963b7c779863912060d747638b311db63bbc263430f844e0c3c437802e8b3b2cac0a7859c8fff2cbc45583c08a17159c5958d6b1ae6142a078cdad1b8e03c21f2c01f003202a41ce83e48feb01ec03a83c08fc70c7c23f47d78d1a107a3d1c4f50d411e4e5358a6903150a0629c82808f230bec2b38d73016a36bc296888b03011bf62b286fc8f1721743bc43639eca21ac1b18f548ee723a435445cb8b963d722eac0910ba91d9640086fa8e6739ac4c247118ca6137237ec6110c1e0c02367c83f0aee026c14489068d872ccc3e1887e8d4b0a2408f818488431f0c1f640d181a210dc1bf84208be32cb44638a790be119de0f1885a8cc7079c42d4641850a1fd231fc1b700a614222f8cb2d114a279c2e945ef89fe15c2276c8c714d613d44fd418185f6159c6b980b50ad213b41fd8da50ac2060454585e88a1f13d428744f18ed2250c15a44dd93aa180c35242f792921372145c4f105160bda2eac11f11090e0e1c185d486cb0e442de40c386ca030c1b042518aea09422efc393135d16c623e86388b3b26340d7459585261cca1bbc7690fdd03e658e887b06ee03e44d18a448ac70ae451c41db96661ee456e82fe821f076c087454d8daa2f7c367453193aa180c1f545299082259228ec16909d10abe73988bb1d1e1b2c3178edf050618fc157450b8eee02d226ec94d167d0f5e1ec83d706c10b7642e82dc88ab1c4437e42cb85963d7206dc45501b5129e3018a69144e23d201ac059006910ae226842a894724c43b9449f93f21e2a17fc2ff181e0bba24dcdd70d39091e40389b9048d100e14687d687a7283c5f28a0a879321ac42843b390d60d8e4578e8d0ec90cd6410881f14a90b6e3b78584853720cc41b8a5483bf17fc36e86a8816319b43f640578862112421240418a4e02c459980570082302407740418a4e02c45998b150f8601043ea885f166215ec4fe89ff023e270c14d856280af149c0588b3300ae302407741d38aee0f2202bcb2b0a22015a0d5c785131103be59987c315ee29c2058cb2b01de144428f8b2d0162053c59988c7085e29ac5988981032e119407180e10dd612ac3e041498036006400e874481df2cc459989f104ee015c0588b2b029e03bc0f38abb04da11b41d940ef9bc62cac3bb8d57093e16b405a8db910fa03346d98dc501e212940a7879f01622ccc02b839913e212ec07786210bde2b9c43c8f6d001618941998c091df62bdc7cb85a70356074c4f88af702921dec38b886d141a077c2de41d39d023a34317882f05060cd47358e731d02254c7698db91aae3cf40e9810d1ad506ae5998b0f165636e40a7879f0162015c1cc895313e212ec07786211f2e0d8c59580b11666015c1cc895313e2053c3cf84bb01de195c2d28de30eee355c24f85ad016a36e443e80cd1b66371407884a50c4217bc5738879001618941998e7f1d1a18bc5968daf1b82047c7b682771da63bec57b8f971e9a3cf416d8e6b0a52231c40289d51ce606ac7ae8f5f03ea29ac1418a1d144214f44c0818510e6273c3c88aa5037618142ad86c30b910d8e6d285e51bc61ddc6ab849f0b5a02d443e80cd1b66371407884a5029e1e7c31085ef15ce21e40058625066639fc746862f165a047c7b682771da63bec7a68f3d05b639ac3ff8597100a39cc7ae8f5f1d4629ac26a828310e6268c1b143b3832e260219ac44d16ae047c13b814f0d0214043ae8aef0616065c214826d066a1e14173836886c729141d942db9bc61ddc6ab849f0b5a02d40a7879f0c4217bc5738b2d1ad6231c24d40ef829e1e7c3bf80ef032e2cb44c08a6b1009093e4ee8428829325644ad8af706b221c406f868d0ef62a4444d8919122e257208ecea3050502c60588b30821b334c6738ae3107a1362058cb2b0162144428f8e7f165a1ddc6ab887d166605246b58d73016a36e40668db31b8a) (q (ReplayFast.packedGroup 6 0x98434b825716660ed405080650cae0bb2032c2e9151201943ef82fe80cb045c41f8a6f0dbe1b8403240a18012038418f876f0cea02e44fd811f14d6125a032cab700ca2adc390823708b21e9c1c089db165626c43158af704560e44450821f111d019627685208093035c070800900520c7c13182610d2e095c59987c30092098459980d70012098c34b825700ca02841308b330aee002418f8257103e265445e84ed14fa0eec41340a185da027c3258a7f05c101962bb82611666002420b841d063e098c12b82e91512019440f8841132a270419184ed023e29f42f18097108a08b2032c26104ae04dc2bb87c301be035c004831f04c6098434b825716560b8455b81170d062bdc53f8721042a027c42e8aab14de1f9c38586b70d6a1e42024cb2f076a047c10788c1013e028417680a3103e21040248995062622f42768065008614ca1dac57b05fd0bb64e98a9509da1fc209bc137013e29f2170c0e1063e1dbc33a8001102903963288a6e805b2cac0db8703005a12fa004cb330f8600245968b1514ca2cbc131826104ae0dfc07282ed0e822cac049876f059e0b84276821915050bb60048b2d01ca299459788c7162a098c13082ed0ede20844ca42ed81262caa102c7530ef503965958009165a039458a826304c208144128751051a00043b7815b022a040c57b84910e42206c3f387ef14820bb2102c009165a039458a8a65165e098c130869704ae2bdc4d3820505450bb645087e0840b231c41f8a7d0bc6047c1028a7914c10b7e4b0866883e715ec24040938206056c57b88328013299459782610d2e095c00481f305be207c0498a7d013e29ba16fca65165e07cc2bb8009162a098c130869704ae035c53e809f013629bc42085e3023e0814176864913ba0ed448b86ad09ea18142fb85190e061a9c16f867d16551a9e3b78237045626c4595464985da113421442ed94ca0dfc59741f394ca1a9c57b8b2b04c2098c08a849113e220fc34b800901ae29bc324815b0d4a1b1442e81030e4208dc51386510e361ee43c5876d05da077c280822f03e6225c504471b907e00245358a6905d91aa60818af702b620aa353c7f5165d0bb606b8a65165e098c34b825715161e2c3b786a9022a2a8a004c6a714ca2cbc131826104ae0bb44f88a850d4e1b6c36e8a65165e098c13086970f7220fc595800901a61dbc16787b9162a26ac56f42ed94fa15dc08f85e3040b026c2bb8a6b14d2029c16a820481a72c54081815b0e4221741518a290e35002654286a714d61b8436f8b1514ca2cbc131826104ae29a453180d30f722cac2ae8825145228b42c480090d6e262417681030edd28b658a8a2d0b4d221659581b71109034e53e8577023e026c43980d2950b1a9c5318a6709d51fd6545876e8d4f2bdc3538b151656098c1308a65165e2a2c3b781030e4208dc389815b04fe289c1084219965e15dc08f809b0fea0862415c7210b771f0c2dd46a78d4e2cac41588250db61b8436e8a65165e098c1308a8b0ede056c08a8103150a1c8457b89f10e361fbc53b8a6d0b521da22c5c2d70b152a2e16785de8d4f2cac3a88741103e20ac3a9882501ae2994597826304c21a5c12b8a7d023e027c351818d0c0a1a9c3c5c44d03a11a8e12b826114fa026c04f867d000a14f454582610d2e1a8c3c54a8b889a0dfc34282e3147a0f9c1f4866f16020752351c3b70cd2056c3514a89965e0dfc38049b18d062bdc4198ab6897713cc25d84e88beb1b6c4d885f4950b12445954a838cfa26023dec44d0f7a2cb2385c8070e1529d655f822c94e711342144a6596662c5402548b9807622e2518cb3313e2247a50bcb33162a012a04ccd6b1656334c41e8a8280ef2cbc04c8076839f08b433e8039039d13ee27d85b3023e2bb2157cb2f1d7e12341574a1596561a1446b41a18fde06843f34a1384ee19fa386c785126d137638688490cae2f7426e49f392a60e3459745d793e6175a332c665136226a2508cb2d0d821db41548a9291af2cac0d78b5703610a8e3e188d68383070400182a293f32cbc21b88688e531ca41c74385864a0c8c4fc867481a70e140694a0b85422cca4fcc12d1371277e189851c939f08bc002867c819709dc06549c392620e524dfc9e310a126e611385b3020526d60d9811b031d14de59882cf0a6d1e0e59689310f0526be53285270c7d26564f88a7914a904ce597837f05d104960998125102b27c453c8814896b12d41584499891a3bba069cb31045a034c24c49898e4204c43f3498794f22cb24b7c605068223ea4b4c6ed0b9505fe21c81a302fd259e20c84c681cb27f415086130d21031606280e50929259651e83e70cde21741d44459950a11624aecb3109ea0e124aac64914dd11664f5845892a3113c129494d850a024a0c4c11b03660622487cb3310da243a3dacb33076e14fa3d5c143027605043d54791871e0e523b2c69b16590b461688d7d019a21f46ab8b871afd06ae06b81aa8d4b1f0c4b7446388c61ed2140c28d050103fe09a80fe86cb04bc1b2433186621e4207cc0f9165907e609281f88d23049434842e985d22cba112c2250ec918fe31f8b2a8a672104352446b92aa11aa278c53309e1157642e855c8baf25442eb489192a62242240cb330b4e302c177430989022cca163c309058d11061478440821f11d40874151863a) (ReplayFast.packedGroup 6 0x27c433c42ff87ce13dc3378b010fcd0bbe07884a485db1b844f186d485c32774398411985b225ba045c1190116085216ec0091661040e0818b2a856b20ec4218b3e855f1c8450a42a7922227ea151c62f0c6229ec7464291844a373a140c2fb0ad1028609880a0844b24bc49682250a0a1bea07ec0fd015203ea13fc67500fd098e6b980b480c72cb4010802300c50986171899c84bf2ccc58a842084af180c48e421f9b8a376a10ccb2d1cfe165c20c4075962a01d20d7c37f0939018e226806280eb0a3403a419980ba0c7c178844d0a3e244c1b04193891a2cba0c0c53d017d05de3e185a682cb12c425a415b80122cc209bcb010e4208d413f41279602169a081c1270366235a072cb2d118e1b1a04bc60d1385022e04580970315034e0048b30817f20fc07240a181422caa05dcb15166502e60bb85c481472cac02d8b2b025a028628f82b081333b9c2048ee88127008c00f81190cfa2bba040c6530be901f6293861480cf1c8446b40458dc22784369402995f6218453b89e880132ccc0708029001227dc07185b3162a01f44b0895f051a011453c85aa808b00a434b825f0012038c06f807d0b66257c4b0828d162a27dc13185ab0a4e011420b8415120e01744cd82dc808b00244fb80e30b662c54014807d12be25841468b2d073201145358a57063e11342144045801200a412b807d165a254c59783990ae2011411b8787089a10a2022c00901c616cc58a89f70052095c12f826100fa257c4b0828d04c616ac2938b2b165a254c5978399076e289c348878d00ba2794022839b01021dbc3c380bb017e112c2298291131a15ac033407d93ee2c54361402980521f0c59940758a722652024c11f10e500a6004826304be095c5998b15009220943a08b2b005206cc35084ed165a235c3908081024e1dbc04983a880530124595874116662c54131802909da01d40db898080eb038c00480e10dd601243a0802901be035c66982fb0ace03340058ce7107a142c6d986250c4236bc2cd8b2b0eee355c6b5852d07f61a7419987530ea2207c4128f971e9a16cc769826304c2097c34b8257155e02645998b1513ee01d408f886d121e0bbc2bd820f013e0bb203acaaf19a60bec2b380cd0016339c41e850b1b6618946d7859b16561ddc6b5852d07f61a741998f9716661bac7a685b31eda3b4c4fb8b2f1d7e0dfc03a8db9097a1c9c55585e7134e3bec49a8e6b10d63cf403e8005151208bc4ee81de80fb01f431a8f5d0ab6122404340999cfe02645998b1500950266597837f073a026416b84330789026675f8f6d0012098412b8e6b0b2e21ac79e86331d1a11f47518efb1d7e1b2c76f8ef30c72238448188af0e923d7417584890431024e00086670519021e36e85ff0d5d01f64d185e88053035c66982fb0ace033400580df19ce20f42858db30c4a01243a086211b5e166c59587771aae35ac29683fb0d3a0ccc41280e3001203845998b151f2e16cc7b68ed313ee098c130825f04ae2cb4740844d00fa2cb459580e10012098c12f8257036e1c0c46b806101021dbc01488fc80fb2abc03e8b2d16662c5403a804b165d01f66dc872701ba179c5978ebf1df624d4735886b1d1a18bc23e807d1d022cb42d2876d0bd2253c739882f12cd01f60c08a7d1ce620bc04d8e89098e104c58e4075889a2cac4fb837f00ca0e7458085830b2228f42a080bf05c6089c116808111ae226c2f7886908522634039834908cd01265998af701c600240708a710af627dc5998b150a822cbc4d5825704be098413185b300921a5c2d5852714f22cb4442839d00ea2cb422680091666037c131825f0d2e001454482e3082e25941f389070e2e19bc02e885d127901d61168b1505461574367807514f9019622684d280c72cb4185836c80bf2c044cc404996661b145998b2b008b008c00f8b1513ee1a8433e848b08da06bc043855d0bc5010e3a08528805303040148226807714043508685073a00ec3814009966600240218b2d06363db41858e6b01c21e1c06b8cd305f6159c066800b01be339c41e850b1b66189477d8417063e098c130825f162a27c43c68b2b1ad602646ab815b0eee1aa457b8daf02060a9c769859b0e42048c096885d0f861a743168f4d034221ac022883f066a06042938f3d110a3e5c50b82af165e21a404d89ba808b2c544f887c315ee15040048043165a0c6c18f8b1513e21e34131825701ae1a5c12f841706160984070878716562bdc08a815b0206048c3e180930d4a0114568852714ee221402486050e062f1c15187530e42028442e8237083a2cbc43489a7073a027c1e38a6f05b21a8c23185a9056901265958047165e21a44d38a89013621ea023c9d5074901160ad81030e421f0c42e81a1025a048c08a8a6b01a621cc36e85ff087229bc04f88688087010c58a8b3280872ccc326811f04c613b453c825f04c2002407080df00fa012406b8029063e1a5c12b818510e60cbc021804700c6017c032832f008601141948605002e0c9c0818721046e2cac0b28af7012607b414040658ede19d417080b9132a27ec0cc819313e2299c5318497103e29bc27589a680930024070826304c2097c599807d00ca012203ec31b0f0e0d641ad823713e22cac03e82b101262bdc24887211035028642e87270fdd019606b883f001210743d6841704c6))))) (q (q (q (ReplayFast.packedGroup 6 0x104a2f3c597106115be73588130ade14a22ecc5e711b5146e5978ebf091a290a0b9c0f50ec5030e061867c82af05cc0ab883888c3231c0cc8b2c87672ccc57a874a817f02fc5998add01dd0d6637086b50d7621445898a770a35056e59989f1162a1304092890e817f1a2c1d98b330f722cbc42e8a79118e02fc306815b06c6120c0ad83d4817f217459987b90766231c53c860d06b2120c597885d166620fc3dc8b1510720ecc3a8864d14f227c44658b31179a0d642d488c70e0a11641e980bf086e0dfc3c0816b00ba0a5c2da81cf0aee069205fc9f114f22c5405f862f01ca2064450846086c711341b1448395ee28421e9cb330dc21b7c2b3435987662ccc41f885d0f722c5441c8a7913e22cc422c860d179a0024463870502d616a45978919089a0d6459783b3166620fc42e87b9162a20e40b98b3100121134353816b00ba0a5c2da835508fd0d662f68af701de0f4c10d86e715ae120c3e787690b1217640dd873f03590d561aa83590d5f18fc0d743b38d162cb42268b2f05ba0d8c42e8b2d0da62cbc599883f0f722c5441c81730d5e39ac3538ed30d8a355c43e82990a0a122c3bb8f3d1ad60b7420c84c3136616946dc844d06fe3a047cb848d1d7e3d347b683b286c70c6c23f400b8016189c316863308fa18e44708cd303be0a042438a870c9e370437e849b06c50ece77d800b0c4e18b4319847d0c722384170872519a6077c1408487150e0eca0c0cf5d1ebe060424346d385ba0f520d6c05d0e4206b20c0ca1f14420602156c00505590ece6e0874909360eca164cb330a7e231c4b082c88d9f1024763456b9ae615aa365caff0ed9050e0a1818085932ccc58a89f10a0620520ebc8a514f2283c0eb82c88d6f2ccc4f884df0f691abe16e85688d53169424d46a78ea21ed21bec31b06f91a8e58e85288d3b274449688f68cd31d045348b1514b10d2e2098b1c856f0c4c33442a185420ada0edc8930a5903d673981da81d32a1c5504079889a2cbc1bf84370f0208b401c867d045a1d141cd80f501d2039c03c834b084d174e18d85d28d2f002420f469182aa054c4ca467b8f0e19ea341c5d11665179618d88ba83b714642f24073966621b40ed404f809e01ca260ca7911a112e625c84c1035119ae595814f0d0a12fa334c31f0616261c52a464985ba378a0acc22702b21902082cdb90f660412323c6ed090e1bd42e5452d906220b429642418482288a31bcda50b59106e20d88da8c6b168c7698eda8c6313d40c4462f907e2552311c1b700a601e2310c42d086a226c59e850d073518762458da501e1185621e89dd11dd17d633a8554818f031c59745ef93ba108a2f6c41908be08ba225ce750add0996433885d04c9106e225841a85eb032417a45e989ea21ca2f3ced30c39104e20988d2880f2ccc4af885e850704742eb828287872cbc4c6889b080e0f0a2f2c8310a5a175e53d8e888a3b3af44bc8ebe809309dc024448f891e0b741ea8b2a891f057428e8277091d147618d80e301c222ec59544958636145c28e417984da2ac423240d98cfa05e416a80d90929174e18f878c8ba32c5402545bf872e0e4c4378b3306fe2cbc3cf8b1500950bee17d866b1ad60a022d7c0df053a09920d4c1a91655072652281c90b3116b65508a230a1615d61208532810b2cac02d829d0109031e21b80c684df09dc137857199ce20f42cf456b8eee02d200ec44d003a0b8c0d74569889a0c2c32345678b1211c42d345618eee16622a5c14f113915260db81b300c90ff6597837f0fb50fde33e83f707fa2632299cdb90b3101ce597837f10d21c04039822c828f051c3358d6b10a5105e5438416893b188c24e44b189ee1414312848b0961096e24c825a8a5b3a9436545299d4a1ea2141cea50505148675187a8854721e4151451990f23a3a28ac86b0545144e6ec869c8a17376457342d185a236c2005c2d1001503360668db08a0b03346d944f7819a002a26cc8350b5d134e41a85e4899720d46d742fb85f616b2263c2fb0acd051e0a385ac85ff28f417f43bb8ffe0eea0e7c14f039d0e160a9838486530ca459943658a222caa07fc13901fd072e3e28364829b072c599412d829a04b21fdc95b07f500a65898028896b23342eb41f9825e07e2235c7b108d51276312849c8963129431b449d85de18da248c8d5092112660a385668923184c265448b9b72169410f40818ff20202184c50113690ade1db885e83972c544f886c2838f15ec18441c5839607140e382b689132c04538448184aa2842096c12d0a9111b62b084d882ff27540bf44538e3a1f9a0d2c453165d066e0cd81a50fd9114e1f7889884a71454129444b8c32258a0f7c1591371022622683ab01121e1a052c08f014a0e2c0f785be8843211c2ec441b9d7e2cbc30c8498817302e42e941a38c06068a20cc7ad10ba1b0220bc777165510564a2841b16390dce0f387d48587004c00683730585102658e89ad14f617b2187c227006e0c3a1fdc7c715590f1657f8938812b2cbc04a851287770f0c1e089dd05b223ea143c575050e10d42e843a588ba10a21c8c7d10d590db65368a6314c109861ce822d04c20fa212bc9d504ad06a60d482b086b73a0459682a30c662b1c43542bf965a113415f4349829e1e7a19ac9fd054227fc2a540b195f202c2137c14f04dd0ca65758a4a864f) (q (ReplayFast.packedGroup 6 0x121c4988783153a278c5008a0306ed002e228891a800f39fc59688930bcd00160a7800700162c54002829700c60dfc03a844d003a20fc3dc81030156148c1ce81af0912160c2c882e713e22b6c56b8b310d16272c052886110ae16ac2938a6d00a61ba42c480590f7e08f4113843502561672003c00b162a001414b806306fe01d4226801d19a6131c27b848d0eee001c74087b91eda3b4c3a887410ea6355c14c8d6b020602a4140850501560e740d78f4d1f2e01cc543862509123afc2cd857b16623cf477d868b0b1639ac316805f00b60d4c1a689091d2a1aa43198a2b08fa20c431c8edf11c23bcc48188af1eaa196c37e8f650302093c3e9405f80c6002c58a8005052e01d4081839d0ea602a43a8844d00e61ee41bf80ab09122c0459885230b06164434589f115ae2b6c0d782b9003a20fc02f810306a206a4284812b11361e1c047886880bf014c502872111ae226c21440538a4e29b453b8509010a1ba2005c075000a2c5402f80750036014c58a8005052e06dc001806306fe20fc3dc89af015206c439089f110ba2bdc11a86c300161cdc3f9405f93e218fc29385aa803b018c03a80050f722c540a789f10112001403a8063162a1ee40a78297020627c421b837f0ea21d4c02f8b1500ea00140a7874100c60a5c08187530ea227c400e80531662243c03c405f80ca148c487805f00ed02260448b308153113428f82f10d5d02262d585270c7e022414b8102811310dc1bf80650a462c042a0878080c72cbc58a804a80870b8c0314007962a001c53c812f026a04e4201400793e21ee4003804315ba049a021c08900ea2c5441f87b9029e03f4002868b052e0dfc22c89f1000e2c0409385930b06164456d8ad71662231c38383d30dd218bc04f881b0e42235c50a889b0879001e0448075029e113407e80050d160a5c081835506fe010c2a4806511ae014c31f8721026204dc292835f0cde02cc51e82ed07e2039c00386210151039e2d48b15118e27c4383868b08b229e422b8b3f08e2283440d8a1b0a7a18ba044c9f1162a153c0028b15052e01d43dc814f13e203f407d815711ae04ac21b810306fe010c080805f045201dc0448b310a46039c0a4410182060dfc2268b1500ca014c31f8039026e1494286834f06be19bc0598623147a1b8c08081450a9a0a3c0c382a682af10dc1bf8549036e06cc02f80770a4504de30d854906be0e6a07ec413165d03ee463815a80eb2c5459689f10a9e053c03a40a9874a1b4203acb2d118e02a441f8b2d14f227c402187b9162a27ec46884590d161c1c53383d30c5e01d4450837511ca1dca054cb2d118e2cc458a8b2d13f603ec054837f086e1e04535818904fa073c0a482d503a503ee59688c7165e2cb40ad40a9965a056a042c89b0f7d001600287410f722c5442e89ca80a311341d540059662355c43e800519ce051c282848b0b4a36e427b86270eee35ac4298a871b82126c19987b910ba130c20c89b3162a1a2c0ab82dd00962cbc24689f11d7e20fc7b68ed31f2e05340778f3d15b62b5c77d85691cd6145423e863911c20144571819d01ea39cc76f8ef3120622bc4118f4111b61e7458e8e891d021f7c22c88c70e0e1ba2028c38d165d002e3378667114e1a943428a1507361c8429381ec800b2cc43dc885d098610644d98b1513961d440ab844d00962cbc4f88af7135605943458d5710fa0a64282848b053a016c0a782dd1d7e20fc2d28db9134e3e5c0a680ef1e7a3bec2b48e6b00a200142938f4d0d160a646b5829d029e0b742468af713e21ddc6ab8b151eda3b4c33786670d4a289c0f68721142a0f9c171835f06a203f40054005903a1af439087d911ae06cc0428005034a227a042c67d00f202a407d405182ae0b7458a804b165e1ee442e89cb01de27c457b89ab089a05940b587510d160a7402d814f107e014404282b1073a1c8409b896507521fbc51382e30d721f6407e8a6e81f729bc37180fa80173a041d6800a82d70a7402d814f07ca05ac29381990cde263c45382af1409066640e8721142a066446b416b87ca014404282b1073a0984390816a833322b433e416b915228120b2c2f10a3e016c14e816481fb09f40a7805b08b60a7407e867d0e8a0e6c08d85270f26297a0b2c1a90cd61c8417f4157965a29e457b89f100861ee458a80ef15b6231c38285ab0536209426181570f722cb453c8b1513e203bc2d588250986231c3828adb0832116407286c9137d055e22c82a907a60dd426788a10cce2052094c3991161028673a8e890829010e3dc8b1500ba217441f89cb017e1a2c021816b02ae11340cc851f0142012c57b89f1165e26ac538857b15b62cc4382835902ca2cbc13e84370251059653787d902ca1af2050c297014105963f7866f035a1a142db4157962a1ee442e89cb107e1a2c0b5875102ae02fc02e8b2d0c1a27c422c8a790b52118438388cb09060a5c09885930b6a12fc25c8165056206dc25582e51662243c59789f906fe0ebc21b87c109261f6a172c52f165e0dfc33582e507c619bc1e984ce85cb0dfc22882e48a5f20fc3dc8b1510ba055c34589cb0ea221b432b8a6f0d6a14bc3d04523803a08b2209cb1500950fe61fc83f6825305243c081a50fb619f408d81290f26148a011cdcf100e3732010c0230042104a2f6c13b027a26ca00cc0190036) (ReplayFast.packedGroup 6 0x13d408f882102ba09dc3db8049030a00942d9893f0f0a125c05688c111290256597838b012908f677d81f283db18ec46e88e103b5062632c84f082fb123415241499ce63db479e8b310f6a3b4c03280731df6123476d88e112060a3a052cb3315f21d2a029c0a500a6053c44e41099ea20422038cf6d00e1014e02980d7089a161c1af8b2e80a72ccc3d980a5165a014c53c88c702922b7430f83990efe01fc43382fe8293014c1e58b2e821306bc46f40719e7a01c207ec195031d014e5968b3300a627c457b8b3109da1ecc2d3857b07a62cbc4d5827d029e10dc07e80a51666014c4f88b2d14f21ecc57b89ab07a62cbc18f898b0d3e1c94433845d114503f60a481890fb5030675e80a880e33b4c246823c80a70c7c73f8b2d16661ecc052827d029e378c5878b0b0ff63bec67380d70efe0bcc24c8867053e2bdc53c84c30d8226cc02980c109c6020c7b681091aae051c1d584b1091618cc2528071014a07b2038ce6b0696007415480fd0f7628ac1a68a9d023a2cbc15c8add0c3e0e64212843f16620f8c79e8855075a3d344bf84b300660fa403883f70e05042659987b30d822cb453c8af7063e042459987b30d82130c5968a79063e0c5416087bb0b0904261a58a11069a0734597405396661ecc05287fb0efe219c26186c113662cb453c8af70b4a36e46738499030e0a7c0a780d714a60bcc77d8b0b161e0c7c73f827d1bc6014c05281ec80a739ac1a5801d142203f43dd832b069a3b4c3198b2f1d7a2b740e6847d0c3e355c1cc8147166210942f0850500a610fc218848b0c723cf425288e101521d8c48181af0cee078410181ff0cea3db40bd830102ca15947b281611e9a1ce4084823f02f90f8e3fd8ce71aae051c3bb8a8710a635aa07ecb2d13ce03f21e9c7b315ee15021e5c37f0fc90f26237851f0dd61e1c48643ad9cfe39ac515808906a50eae06b887d0a0a051c673867710de1e7a1d4c2f911050e6e7a0892702c90e360b583778afa0594180435f96662b7405280d70c3e21c418e831706bd0dd618e82c086bf1e1442d4359965a0edc4cf8874851f23747a081b103ca15940b2828e83db035c3cd885a8143028404440a3853a028a0e0c65903da05ec7ae8f5f0602135c0e0816486ab25844af8a270e9d0d4e739806506a301cc0f9434f85ae2cc20efc8e1000e077a11ec639047902ae5158ed30a5a39cc0328e8911c207b40b089030ec602ac03941d382f6074a033c239101e19f4033434d88ba161a0bec2d902f90d2e04b84810d8d0cee0b08f650aca18ec46e88e11e82072c7a8847685ff128c24142bd857a08ba176cf6d0ac90b9642c8865167d0b765228812839b231c0e642b18b2e1482157cb1d0bda121a153cebd160508f6470823c83830704130423582f608d20e9c1d304890a9631d87eb03e50a3e147824484c71ddc131429b9db617b458140b58eee02d20f6c65903d9076e7a081cb035a07940bd81da83bf193c3b1817b120605840ef423d8ec608f2147c40f050f19640d784111e99098646e85651e82079212dcf410359094e73f8b2d0b2e18ca03cce6b00f1093e0d28edb11c2066411ec64f120605ec0b08235848a3d940e942298ec607ce47089030c9e05840f6c17b03bf3d940edc30103a715940b241cf9dde0cea0e5c47b0ca906c623d8f56835f22bc32a41ad915e3d5a0d4cee11de9069676f863c83333b7c77a418789ee189a0c0c4f70c4905ee7cb860a82d73e5c30841659f2e183a00ec6c1003903660bd80d882b72fbc35340e78b22039a0abc58b165d01de1528076812f025c596404380862cb20a1c13109b104e627c8286826b04d40e5413783b6001a098c2fb099504be473822e814b2cc40028b330f722c5429f812f02622c5432688c70d220292098cb2d11222cbc069838c825f04bc5998005162a1ee429f80d313e504be0028b33162a1ee429f896113e2140c4488b3103e62cb409888c7102a1a44318812e82632ccc3268b2c825f2cbc21b83fd166104ae234851101f5049e53c8804817302e40fa822e8207231c117838f0c0102d612d80b4820311f431d40899cd6022207ec7830ec102fe57f86cb0e51023e5248ec880f339cc10c8ec680eb25a43778646800b001403c86b300e901e6599807500f22cbc4fb8b1501b901e65988b33162a0014047800900ea2ccc1bf80bf091e2cb422c87b913ee01e400284e300e901e620f8a7908ba11443688b2d0b52231c2e1892d00f1023e5988b330f722174261841906fe001403a800906c62c54596885d1396138c4638a410f76107a03ac075166200241ea4085965e0b3c34c83cb078d01d603a8b33011e2cbc5988009000a0d8c3268b2c80eb00140478075166205a4318827d0292021203acb31000a13d424a8b2d14f22ccc57b883f011e2cbc1bf868b0f720024463885d00ea284426186c70bc2077a047c08f166503ee27989de81cf0a944a840ab880a0d2a054ce6b165a39fc2cb83c8814b09f40a4408f962a012a042cb2f086e02141fe40899ce60862042c57b01dd01e6497856680bf204402f40778b22094a02fc05f165901d63458141028501ce769867300c63b7a032ced30c7a18e476f848d1d7a03d2031c5210bae14a2002c0051665017e1c78a3f045d014e0a4840507fe2abc0f8867d031224c43818a6b14b900765968f5f0596))) (q (ReplayFast.packedGroup 6 0xca40904163965a11340e88efb1e9a3cf45978ebf091a0dfc23f843d1d8e1f5c3b786db03460a9417388d9108e172c1b481bf13c225242e3408f9aae0aec21280210b463b2431d82a50fd60bac4dd840300321e5c1a140619da6058c6ab860314d201841fd82570db61bcc38886530eb21d9c04785bd008e151a12bccd3098e36941c5832b019a2cac41e8ce7016a03c4252835b1b7236b46e08f4d1e7a2cc44dd84130ac20fa46b54061829e047c596844d1df63a045978ebf091a11fc1fb847d0c761d8c3b781f305ce2a2c7ae82eb06d212140db8061031d048617c812111ea17744bd89ef076223643b385bd0a8d08ee5968a690c0611343c381d1149e28ec47a82d903d62cbc1fd80470476107c160823100b2158c55c423b81c61dbc2d9855883d71e1c226847f01c60c620f4c5bf0fed058e41e8cd319ce114a090c4b507f619b43018b2d089a2c2c58789f1146e233c51381e91572275c38e82b90a7a0e8c1b4886710b20bdc0b184a10d1a25ec46c40459cd620f47a68e81165a2cac79e8b3119a6131c6d2838b019a378c195811f04ee053c2a585af10c609b413a8db919ce2c3c585868d01c2038c433829f016a3bec6d680f11b8212941ad8a2b0bca3db40228239080a10044608a230af615dc2b6857307c639cc5978ebd06f63a241fb8b1d0c763b1c1c682a50cda254c25a8075090e1b5c3038376808b2cac77d814f0b5e339c2a58db91bc639ac41e8cd3008a116c0228ed31d0239ac6f18cd3098e36940668b2b107a053c2d78ce7016a03c42528a2b07160cac1ad854b1b7236b46e08b2d16623bec13b88630d1a2c2c58789f1089a047c3018a6904763bec5858b0f1662047c18f8a4d146e233c46681d1079a04841fd86f3144e04d44eb84550ece07aa11dc46113aa1bcc12b872b0476106408e8a231ce63a2421f44619e9a3a045968f3d16622cbc75f8121091a271423e83f713a218ec3b1809f03e63d747af82cb0b96287442386e888b7355c229c30308ad07ae2fe822e82433d347408b2d1e7a2cc45978ebf091a271423e83f70c761d8c04f81f300ea2362047c603063e293451381d1026a1d9c1d840459d0239ac6f18cd3098e36940668b2b107a053c2d78ce7016a03c42528a2b07160cac1ad8dad165a2cc477d827704da219c431868d16162c3c2a58db90eee3d3479e866d008a35ac2cf85ad0ac20f8c7398e8901f2018c0f58e811cd6378c66984c71b4a0334595883d029e16bc67380b501e2129451587771b5a2cb4598854b1ad6167c2d68e731b72158474480f900c60e2c195835b07c609dc136886710c61a3433680451b823bec5858b0f089a047c7a68f3d0c0629a4047866d1df62bdc52688cf119a04841e683fb08a60e0a047c04d0b46275437983df0e56095c11d82a50832023a0f5cd570576008476484250b46275415280751376172c3d581eb0d9901363368b31165e3afc2468217138a10f404f86db009a202c4c985ce88b33b6c00c8b0288af3b4c6d281431d02131c06682fb01e21294515838b06560d6c7a68b2d1e7a2cc4269850b08260f8c739806505d63a24001801901f20a3c56180731d923b6c0c9443f9cd63d3479e8b31137608ec58e835285132cbc21a809b07e60dfc16c861482430c7c0e88e81165a2cc45978ebf0aee12343f183f70d1a10f436d81a311b20a2404f8643041e289c0908134887b3d3479e8b31137608ec58182a4886b2cbc2bb809b07e60dfc1e0443193aa277409944259e9a3cf45988da5165e3afc2468ec70c761fac152819305d626ec30c89430f2e0aaa209ce8114562cb428583e31ce6104c1a944199b9a373c2d084d1101a0aca1d5cda515420eaa062cb2f1662031416a83c682c711940b1886f0f0e1912122ced31e9a3cf41228b30882b254c48f424580e63b1c4818245049d0f7e24385fd108e21342e5438b819a0602169c9d50ca61b6c48b41d39e7a2cc43f58619120623740b08f410cb207940e942459db602b60b08f5d1ebe196426b8a2102f6223405682448253113413b8b31023e0c2c57982d3084e15ec09442d3966214041c582d2846b39cc3b18e8912062c741ef823488273a2407c440f88660252201cf3d120605844708b3103e607040a089ba87ff0a24512402199a600821fec0750dee156a182cad5157900866d28ac3004200644d1830487ef20c429680210032268c51142ab99a6339c15542358c762374470823487e31f3c46c4305907a0c120b9c17303e50fa6669857087cb2cc42bb86b0879712341e58b2e851f36942ad848712860a3a0e4cda5080a0ffc1e581c8845320c411443e3823a0a0c1b8882883273cf45988f4d120605841ae865902f60c040b2856503ca3d04130819311b90e2e280838a8797008c462888c875b3b1c0ed438d9e9a3b4c79e838d16610eae24d85750a250e360398ec71db60982050c0a11d8d04267a08f3d16623d342ad810885bf192c16f438b83c2078c2a8875d044d08d67a0823484c3238448181610cb207cc0bd8f5d1ebe0c0426b8a2102ca223413041db882218640d4890303b6168c0f641db9da6019430488e1095a076a1bbc3cd0fa90d7e46e81da85ff29a429842ab907a0c12147c5990f2e291211ac1b1039608d213ec6590719002e1bf800a847f05ac7b08376830b09dc15540ad84c20592012cb310aee) (q (ReplayFast.packedGroup 6 0x2b207ccf6d1276145c07d40d9965e10cc596830b089a0dfc21440ab94d2180c59983fb0bfa1c64423896b12ee25d4159877511fe1f14513408b889a0c2c28b80fb02d211d4239876f0772107c1a2802f058101f6596844d061629a425a82f901160e4c1ec8369066e108c3b782370706289c37c807d14b5022e596844d061610a42c2833706d20b9c3b782370706289c37c8a5b0a4e255a034cb2d089a107c160805907ad00a602c8478803f2cbc1bf857705d22a2411640199666007c014804d16622cb400c8029165e11342bb80090f6e07843c3847e80332cc459785770052007c59689f10f6e078433c8399003211343c387d68033007c0148b2d13e219e41cc81d91b722cac0f08b2f19a6131c6d2838b1cd6378c1958ebf0eee20f47a68e811e7a03342468069165e123400f8029165a27c433c839903b236e45988b2b03c215dc3db8cd3098e36941c58e6b1bc60cac75f877703ce20f474080cd089a0d243c38a2f19ce02d46d680f11b8212941ad8a2b08fa0fdc00c8b3103d62cb200ccf6d1ad60fa42d685991ce601147448efb011e006421e835503461cf43b385bc80d3355c17d8dad01e23704252835b145611f41fb863b0692339c26980451d8e1fac1838069166215dc3db8b2d0f0e11340a78277023e13d429b89c10632009433f817900b210ac14f847911360364124887e80d33db46b580211df6074a026c1e715ee27c42a04029966600a42e88029003e01345988b2d089a2cbc1bf80690f86217413b8af7166229f404f811f042e15dc4608b2b0d16053c00480c305c21f8c385808b14d6084440f83b114de1814156853c81172304045887314ea245a034c9f10155013601485d116562cb4597844d06361b1413b8b310aee054c27a811f165a230429d85e90cfe062c11680d905c60da2014cb3300d23a047358de319a6131c6d280cd165620f40a782770c52339c05a80f1094a28ac1c5832b06b6197c6dc8dad1b8209ac3bb8b31023e00a400f8b2d1e7a038407185e51eda01346ab830309a616b40228e7307c601940318073060e3bec22b8245118215dc75e404d8c0629a4023804c80d32cc413b8b2f023e15dc4608b2d1bc63a047358cd3098e36940668b2b107a053c3148ce7016a03c42528a2b0cbe36e46d68dc11d7e0fdc1c5832b06b611f4014826b0eee007c0348b310aee1edc59580e30bc901a67b68d6b07d216640228efb00333cf47a68b2f091a3b4c3b18ebf1d8e3b6c1ab81610c720c1c598833b143226ec1758189027600641a3828f159101364f88b1907f6233c3a740299666007c5988af5009a27544a980690d1627c401484b5038e03e42a0830506421f243e583dd144e17dc1b6811f0f9e1ab41ff843881f31a2c3a9828d07ba0b7a034c04d12a6168c4ea801f15ea39ac41e8f4d1d022cb45958f3d1662334c2638da5071603346f1832b13e212d477d8541060a28c4190857b023e1ddc2a5834904ee083c6dc8ce704d6027c0348b191ad602d42cf85610d1a038c38c85f701f236b40788105075616b402289330bca121c6ab835b145639cc1f180631eda0a940108ec881f329a44ea8689119e1d0c1b38a6106da25ec53b83f0809b007c5958b31165e15dc026811f018603e2090c75302b503e601489f10d162bd42dd866d0f86217436180ef080e09dc38b871d0fda258410a87b50442289c352828d10161c7c1b6812f05690136595854b16562cb45988efb19a6131c6d2838b1cd6378c1958b2f0aee3afc74080cd1b7235ac1318dad01e23704252835b145611f41fb811f0eee0d2413b814f0f6e0fa4460826b04da16b434680e310ce39cc2f28e891eda0132061c00907a902ae2e986968043339c740810d0041007e00f8b32808f23340234061849a1652022ce810a161e2407c401f962a01140f181e1165a2cac598844d0f0e018404783fb003e3db45278a3b146622ec118805901c61dc451c80471611007e5988b15008a07845958b2d03c611343c38061011e334c2638da5071639ac6f1832b019a20f40f48ce7016a03c4252835b1d0228ac0ec8db91b5a37042008a2307c608e400f811f1df62e340558b31162a01140f08b2b165a078c226878700c2023c7408e6b1bc607646dc8da519a620f40f48ce7016a36b46e08401144639cc74484c707160cac06680f1094a0d6c51583e3080a08e43bb8efb15ee079c7a68f3d12a635ac3ba832907d2158452280f90ade18ec0618b2d096a0fec226878703a227c4301823b14d20482061cd5710963b2415287eb090e09842f68342815702ac75e857706fe11fc04d83f30ede083417382fc815701947408e731d1228ac7a68b2d1e7a02ac157838c811f2cbc21a847f059e1dba030cb2b162a053c02281e3165a07845988787089a01847b6851709ea08ec45d898100b2030a030ce811cd62c546f18cd3098e36940668b2b107a2cb4598804503c2078c3c381e919ce02d407884a514560e2c195835b03b236e46d68dc1089a074477d89f1171a079c7a68f3d00c23a047358b151bc6334c2638da5019a2cac41e8b2d166201140f081e30f0e07a467380b501e21294515838b06560d6c6d687771df607646dc81e71e9a3cf46b583e90ac216b41f18e731d1203e4031808f165a2cc4226878703a22c2c58789f115ee180c11d8a6902c60fec4a984b50eea) (ReplayFast.packedGroup 6 0x3cf45988a691df635ac14483e9137616b40b940699aae0c0c26985ad1ce603d43b18efb1e9a3cf4598819303e63b6c4dd8ec708020b72012caf713e2231c53c89e7114a0cf40eb866d09be0e3c49486130c1a0edc117821b135100865998021004a27c458a80dc804b39ac66984c71b4a0e2c0668b2b107a011c67380b501e218b46f184a50a2a05a400c80211b5a3d3479e8b311df6009446380450a96027a012cd571382047c3bb84f50a9609dc18181b7037606cc33f8db90b5a2abc3028e730a320a0c6b582bb0abe15bc31d88e10156152c57b89f102d22cc4012882108ca2ad40c2897f0a820784192806881573af476387eb1206058432c804b0ab617ac7b2884b02d6186418088dd0735012e36e804a813f12444f888c714f2127c57b83fb079a0ea454882f904562c3c58589051202115438e822510121b1a03bc325117a25fa010cb3300ee011c59880190c9a13d45958153023e08144f888c714f22cbc1bf868b0aee00240618925138201245098685003e18144c88af70f862aac4ee84bd0f76008407c81f480ef2ccc75f8e6b19a6131c6d2838b019a2cac41e804719ce02d4078862d1bc6129428a847d02d200645988b2f0aee36b47a68f3d06fe123453c88c713e2152c410813904ee1edc6dc817915ee3704433829f052601dc0f381e10f0a096433a803100d208c435b8ed30c723bec02683b9083e238405481f5085a128c3b184cd09a2240c511816101123d9450c810880ef2cc42bb87b704ee208408f818511821a340718aab127e07bc25489ec80d3219c1118af713e2231c53c837f161e2c2c026841f03ea11743de87bb0d0e19841d08971114208942e2404d92461dbc1b1404b8c1a22aa023cb2b008e0e640a68348808f2ccc02689f10032231c53c8f4d1cd62cac5988cd3098e36941c580cd06921f0c58a864d0096295416488cb1aae2cbc75f8d6b0532055408f877704ee0a046d680f11df619fc3508873075618b428a847d00d2007c03889dd008d01a67358da5015203d42d68649053a1fdc1388317063a1e12026cb3300322cac59887a50d1621743e18205162a193402580ef02d22cbc2bd811f09ea04e441082770bd2062c3d1867f003e0e7430289dd085a1adc22884f5165e2ccc4f888c714f22bdc026831b0e2611d406d404d83ea008405980770afe06f2010c8c7044614f448b809f03360082023c55b05d624c408c843480430e3c1dd401980422cac00c8b31165a18ac03e844d05820b1c16d40458c061cb2010cb331656053c01080ab0ba100860558021008a2cc400c8b2b0c562cb422682f104ee047c01080ab13aa147c070876f0f0e0f2400085df057e0b644f8804d163209b446785f7032a1e4c47a404584ee0134133402199a6131c6d2838b1cd6378c1958b2b165a2cc400c84111d023cf4066879f1df6339c41e80b51b5a03c4252835b145603ec7b6802116562cb45988c11003218ac055844d00fa0b0402384af083d00866ab87770a960c0c0a18db90b5a166473983e3008a01a4032807311c2240c0d7817b060205942b28f65035a3d042ec80211ad501a6595854b0eee3bec6f18b2d16620064315851f01fe3af42bb83870f6e1dbc3c3806881ff3cf45968cd3098e36941c58e6b065603345958ce7107a02d407884a506b63a045158dad060616b41f18e73028636e42cc804500c602ac59880191d8e076c0108d6a808f0fec03e82c1165a11341788a690c06011c4ea851f0d1a03843b786f30f0e0f2456f836b05b20d9c25084a7079a03fc29a40fb965a2cc4287801881f30c6c23f40d984ee053c0c640ad826e08d2055cb3100322cac3158b2f165a0e1c2bb87b7044e01f6596851f00b20c7415f404396620b3c264401980322ccc596830b165627c403e8b31023e09dc280814f117202ac226804301b204bc75e89a31da620f47a68cd315ee17442a08de30a96079c07c8db904da0a7467380b5020a288c7408b330ba2378c598811f04ee14040a788b91346131c6d280cd043e129409b8b2d06e20e2c199835b1126047477d80ad1d8e2bc452285610b3e35aa06cc44d061604bc59740ab84ee2ccc5958b2d003227c403e80ab082a15ec598811f15ea15040f3820f013e14040a788b90bc6254c2e887c50a9609b4433866d0616275425a854705a61c6412387e90e2e1c54226812e8157036400c407d965a00641858b310a02047c5998371107a3d347408b2b19a6131c6d280cd162a0d246f1854b1df62c3c5858ce704ee053c6dc80b5117236b4078849d1b821294319816301f63db403e8ed3089a010c49a89a31d7a288c0ad847d026e355c0d281a314d2180c4ea8b3307f62bdc79e8b3105a606244ea8ee90a8602ac0f841898ec607cc2ad807507fa0f7c3ac87670ebe251c09a85c9144e181c39188fe80fb2cac5968b3304ee0064185844d03462cb400c8b3116562ccc58a8163023e09dc280814f01f60fec4f88b2d089a0c2c03e8a1315e60ce40c4842883471a343eb88630c8a0e5c0f0830e83130f641b440fb829e145c07d847508e61dbc4bf800d061d058e5968019126a2cba0adced3098e033417d80f107160ccc1ad8dad1b822ccc7408b2d162a07a449a8efb1bc6339c75e8a2309a611f409b8893148a06945788e75071904be2198b04815b3cf40d288e116623b6c12781a91206)))) (q (q (ReplayFast.packedGroup 6 0x4e43ca895d011a1b140da802d01ce1c3c224801e805b2cc408f8b2f04ba15dc42e87c304ee029c0c5809b041a01bc125807b01620dfc1e1844f0b6d008e66984c71b4a0e2c7358de306562cac00c854b1b720334598802d004209dc0a78023043e129428a8efb07f62754021883d1e7a0d240278ce71eda02d46d68dc1144639cc28c828300d2355c2698a450abe15bc0238ebd10960eb2034c8c705fe0cd4443874e805b2cac00c8b31165e00843bb8ebf0086334c2638da5071639ac6f1832b107a03341a4804f19ce02d46d680f1094a145423e80691d7e334c2638da5071639ac6f1832b019a2cac41e80190692339c05a80f1094a145423e8dad166200840278f6d118e152c6dc8b2f0aee1edc3bb80430c56279c6b583e90b5a39cc07a802d118e29a44fd402d9aae00b4236855f13f629e4533868f00ed01a603488c714d227ea034cd57060616b477d8ed3091a39ac5988f6d0aee1edc31584110b2e3cf405680451cfd011e59888c7029e09dc08f85770c562bdc2768a071426011c16781190472230404d876f071e079c10689910e15010e66984c71b4a0e2c7358de30656006441e8b31004210445958f3d019a010c2a58277029e0d246dc8c1119ce3bec05a8dad01e237042528515009e3db40118a231ce6146414180dd19a6131c6d2838b1cd6378c19580cd165620f400c834919ce02d407884a50a2a152c6dc8dad1b822cc4021802104ee053c0118a231ce61464141804f1eda3bec1fd8c110eee3cf43fe809919a6131c6d2838b1cd6378c19580cd165620f400c834919ce02d407884a50a2a1ddc6d6854b1ad6167c2d68e730a320a0c02185a313ce2cc4010804f1eda2c2c5878db90c5615dc3db80691aae04342af856f00ed02666b58ebd0b3e03d404c85991aae2914155855f0759037603288e101ba0fec17f8887013103766ab84d3148a157c0398903035e05ec18081650aca3d940d68f410bb2212a011c11f00461e5c059409994d20be409340779df6231c59884110b2e39ac6d280451cfe1ccc76487eb120602ac2e68291068501a63fe895305fe12444be8376809f053c3158555064601da021ccd3098e36941c58e6b1bc60cac5988021165618ac41e8411019a2cbc75f8577009e339c05a8dad01e2129428a847d00863b4c24687770f6e17d477d8f6d008a02a43b1890301563b6c76380890c6e0fa46b54045870e11343c3876f08fd010e75f8cd3098e36941c58e6b1bc60cac0668b2b107a013c67380b501e2129428a847d1b5a2cc45978577004218ac00c87770a961edc6dc8d6b07d216b42b08e7301ea17d47b68043166218ac59785770f6e17d46f187771b4a16b477d8b0b161e053c4f38ebf1e7a29a43018f6d118e378c208837f00d202242e6848d1d8e24ac20c863b0fd6291447080448087355c4ec855f1d8e00b477d87eb12062cc4208837f0156186439983870f0e271a016c14f04ee2cc408f85771dce3ba42028099081a011c27f84fd0b2a05e4016804281573cf40f68b3080d30e1c3b7846505c2219c47b890b0e99013e1a48b2a809339cc28c87c3162a3b1c09284c10291011e0a7827716621a840248895140d007e59884c5165e15dc0da888b028a1c3c027801f0bb6119a022c733120618641af40219666006401088c714f22cac59889f100d2275424f80450d16081458a8ad107ba1c1446588150d22299c08f80dc808b006401080691df63db47358cd3098e36941c580cd165620f40238ce7016a03c43168dad1e9a378c25285150a9636e402280ab1b82355c0a0813b0f2e288c26981dd1ce6291428c82830abe15bc31d80db1da601cc59887971aae378c6738f3d1b4a334c1308edb1d92212a055ce6b19a6131c6d2838b019a2cac41e804719ce02d4078862d1bc6129428a8019004201a477d8f6d1b5a3d3479e8b311b7200940228d57023e1ddc13b814f0606134c2d68e730a320a0c05580b281bb192c48b84eb0a81036e57b89e7114a254c33240b393aa231c4a5838f0f26118c0dd888911e2012c11740ab9cd639cc28c813d0046121c522855f06a50116463809f008901a600c8b2b008e00844638a7900d219a44f88b151662232c56880c3165e0dfc4638b150d22047c102868b0aee21743e18277155612f43c9867f071e06ec34286050776012c04d89ce80d32cac2a58da51656334c41e804719ce02d46d68db91b822cbc2468ebf1cd6131c1c580cd01e218b46f184a50a2a11f401080191eda3d3479e80690f2e288c73980f50c7602ac75f8cd3098e36940668b2b107a011c67380b501e2378c2528e6b1b5a36e46e080690f2e288c07a8e730db608e4597848d071618b428a847d004227c400c88c714f23db47a68f3d067a3bec6b583e90ac229142af8ec7084a0a946ab8f5d0596180c4c58a69143a2c3c585842f0d3a0b9459f875710021082055ced30ec602cc36d89f1118e29e47b68603131629a45878b0b047a10bc34e85cb0eb21d5c05540b39aae134c522855f1d8e3b6c77d8192815721643c7406996561ddc6dc8b2f091a3afc7358cd3098e36941c580cd107a011c67380b501e218b46f184a50a2a11f40108f6d1b5a00640128ed30c7201a475f8e6b19a6131c6d2838b019a2cac41e804719ce02d4078862d1bc6129428a847d165e123431c80190042231c7b68dad1e9a) (q (ReplayFast.packedGroup 6 0x1134553404780ea0e442ff83910c0a121c2ad8651036e2a043554003800627c45994023862e1912001cb2b0a96000c5958023165a2ccc0a789e7165a231c3d98099011a29e4363402396661ecc00180a5165e2cac59880231eda0c6c38984750099008e77d8f3d16661ecc00180a5165e378c7358cd3098e2cac6b582630a0a0604195848b094a145475f847d029e16bc1f4841710aa03d403488e11ce6111c3bb8db91662008c5958b330f66000c0528b2f166201dc13b826a80473d3404c808d004a26cc7408e89163a3b1c037817d120626ec0b081c10c322b0c0868d5714d20e7c51382888007000c2a58b2a803b2cb42cb8e6b19a6131c28281810656122c25285151cfe28ac08e8ed309ba105c5978ebf10aa123407a808900ca1d8c76389031db60122001c023165a231c59987b316563bec598814f0b5e00747b684f500da1a3407180e10b6602b404c8af7011a29e41c787bb153a2a4c15c80030fa627544ee81d1165e107419188bd03de04543908123075e28341ce8869008e12a2036cefb00462cac0a785af003a06147b6404780da0f9a00ece6b1bc62cac66984c71ad6098c1f4841710aa39cc282848b094a39fc515808900e6240c596859703020cac28a811d0562053c4638b330f6616a47698b310132023453c811f04ee039413680b313d6219c5978ebf003a1234021cec7008d008e5958b3100463db427a837d08ea11cc3b781848047378c66984c7165635ac1318505091612943bb814f0b5e0fa454388551cd6060419585151ce61464141806516661ecc7698f3d1df62cc413b82670d1a008c595814f1bc62cc477d85af04ee099c070868d1cd6334c2638d6b04c614140c0832b0916129428a877707d22a1c42a8e730a320a0c41e8ce71b723b4c5998411025a01dc3c38b2f1d7a1e2c26e80f50fa6355c4ec855f00e63b1c4818edb0132077405540239e9a02640468043091a15dc011811f1b722cac3bb8cd3098e35ac13183e9150e3704735850503020cac24584a50a2a195c4ea84dd01661c646ab848715c6104a011cebf0046029c3e98431134102e6595862b0089010e5978ebd0cae275438c8042815b0e142aa40a79df6378c66984c7165635ac13185050916129428a847d0c7207cc3b180f510aa2a1c1f480df04dd027e32886db0e69026e17c804a81331ecc57b82550985025609e8b2d118e1ecc57b8a790901023636d86510d82219c13288bf04d9022e769848d09b5021646389fa80f71a343e94077870e04b43b7407189a2250445a406f891a1faa034c48d0c750176403844280130024599404b94d2049a023cedb0155010e0ee80418c72008a01dc2cd08e612ea016c1d709be14e405c40239e7a121c4d98228803f29e44f889e7114a137c1ac83c48033045c0f085c0801300640118b2b003e00b459888c70c9a1a4408f800904ee2bcc19683b880472cac00c801f005a008c2a583fb1662047c280814f04ee22e46dc8de31df6231c3bb883d0b2e334c2638da5019a29e44f8849f0752355c3ae809315de284c579832d05f62abc0dd8605068236b4078849d009601046e084a50bd6156c6b58a2305020a8c2cc8a451cea1464141803b13be13ec07083b8807727ec1a488eb19ce0a5458e82b1007618ac2a88b1905821dbc30983a502520e5201dcf6d1e7a3d340378ed300e6240c19d8edb1d8e3af40384023918e2cbc348827b13ee09dc53c8b31165e15dc46381570076008c4c54037965e0b5c207402396622cbc16b8433012a0dbc2fc8022805b2cac58a814f04ee007c5988501023e00b4315855102f21dbc4bf8315006d00b65958019162a152c00f8cd3098e36940668de3107a0d2467380b5093a36e46d68dc101e2129402e8b3100863b4c08f814f0a0209dc45c8efb18221ddc2cb8f3d1e9a01a424f8b1507f6053c280811f14a21dec1158237005a011c239875d02e900b6189802d09760d0450940699eda01a46ab809315de284c18184d3155e06ec302863700960a8c2ad85eb1ad6291473a851905060a5431c8b1d06a101765988b1500863b4c08f814f0a0209dc45c8efb1bc63cf45978ebf0aee10cc1f2827b06fe24d42468157026603147a6825300760bac4d1847d008e288c31c8f6d03bd00de01b80fd0ea9010e0a782770692010c037862b0aa21dbc4bf8991062a01743aa4043823e140445c8b2f008615dc16b832f0612163202ec05d0e9901be06d802480d329a4093849f07f60be2024c193082202aa023cb150922231c4fb860314a228ec272847308ea11a4045876f06de11945978867052e127c1e68af707f6088c0fa822b0e3a04d44c187e70096025c3ad86bf02fd010e597857708660dfc0ab83d1085100b64ea8a69118e180c189816909760b64166833f11fe0ee404f810f0edd008e597837f08662cc42bb83130efa0dbc0978117010a1dba010cb2f02ae0f44097401f9666008c2e88b2b0046007c0618b30803f39ac66984c71b4a0e2c0668b2b003200840118b2f003e1b146ab82fb01e218b46d68b31118e1ddc08f85771d7e36e413b8dc1029e00b46b582810756166428a847d008629ac3c98a070d4221cc34282d5134608b40ce809b1ce60124106821900de2482021cb15118e27ea016c02300322c5400f87c30591007e0118b2b00422cc408f8b2f0aee11a4288815309ea) (ReplayFast.packedGroup 6 0x3a412085330a15002e4a986650ed5001e004800716662c5400587b9024227c457a800311222cbc2198b31134e26ac16b83c701a60adc1e884268017001c0028b2a800f001c001893500162cac0038003166223b401b81f9165a2ccc4f888ed0006137c00f83b707ea187c2bd8156803b2cb44528a7903f22bfc277802d1659002e00380030866002c0018007126a2cb453c837f0866231c012884914d213745958b33069e1ecc2178b3102be15dc00e88e9041209b41358867052e1a340438482804b2cc45998cd3098e339c41e80250a0a06046ab80670006001c49a8de3094a013459688c70b2e29e473f837f091a3b4c77d8f3d165635ac02187770662020c4e6806b014a238404689030156237476d80a11d7e2b744ea861f12da01042a580990f760e3c2c2807b1525018e0318eda8037112c3674007800e2cbc4764007800e137459740078b4a3b4c77d8cd3098e35ac051850516562cbc32b8ebd1bc6000c6ab8777029e0a0403284a5015e36e45728a2316662b7430f839906f2010c04c8083000e0dc4185844d014e20c43eb89dd1662006c3b180ad12062c0c5748efb16561ddc6698d6b0146131c2828d57050201940c08de3094a0ccc5728a230546010c041800306e220c403986171e7a02aa003cb33015e2cbc0018add0c3e0e641bc809900862cac3bb8cd31ad6028c26385051aae0a0403281811bc6129419985a51b722b9451182a31da63bec75e8007014201cc76d819912060d740498b311e7a02aa056cde319a635ac0518b2b0eee355c1408ae51446000c2258b0704ee1a0200dc0030a0202b400d888c8127000c46e8093111902be2a58b2a814339fc05040ad83e22abc36e811b122d02ae12d828700ee0c040b28089012a10447a68578814f0c2c53940a58b2e1a8a047cf61011d028e26382631655027e59584990ad502567b382ec811f3d9c2be408b9eca05aa044cf6505d9020e73a851880ef3db40bd4075823a0692039c47d034901ae08e863880cf04c42cd4065950e166a031c4091d91016e58e8ec8809b0ccc1294049893a094a01bcb2f0c5615dc01b83110041011e07082c2808b080c10083be804b02d4595401d840608041de40038006002403a80030012001459540039666002400e8add000600944a98372804b000c0ec8b2b0692000c004801d1656011c599814f0eee3bec7b68025165a165c73f8de31cd6334c2638d6b04c614140c0832b0c6618742528a2b023a3b4c1f484dd012a2a1c021885503fa07fc3998e73011201940598ec90ade01cc09d8edb03ba0112023c0250012007400181e716662b744f8861f07a628cc5288af7165a02543bd894b10da1c74407401d803a000c0ec8b33004a2cb446380090b52279c00181e715f219b453c85cd069602fc49785530ca21b6c2e7885910ca0f82022c90300922cc200ec01d06922caa021cb2b0eee35ac6ab8de30a961e6200ec00303b2009475f8de319a6131c00e8d5705f6141441e8ce70606105c2cd84a501522cb42cb8e7f1cd60604195863308fa2cac3bb8d6b066202247638db9021a1ccc7698edb165e123475f8609039e1d8c31c808b06ba3cf47a081b11662079477d80770ce2010c2088f4d137a09f200ec00303b20072020c661013d00766f18b2b1ad601047b68b311df60d240128cd3098e098c00483e90039010659780251656002459980410005010e0e5823e80832cb44638a69029e180c1bf81e703fa07840f18675012a2bdc41081790ede219c22282a911ed009601280431666002444880408087002402080051655010602081d900050106595814f0f3e000c00480251656053c0208b33009a010c56e861f1e7a0e647a68b0f16623bec476844d0b52378c7358cd3098e35ac131850503020cac30e84a50a2a36e47b6877713aa0fa426e8a871aae21540f081e3021a39cc3c388130a320a0c3eb804706a5010e0018009004a01045988efb11da3b4c5998de31cd6334c2638b2b1ad6098c28281810656187425285151b723db43bb841100b60fa426e8a871aae21540868e7310261464141806300e6240c04c81fb03c601140a58ebd111a010a02dc2f1089a2cac0a7829d01be028c02d85bf03d224545298269097e1e1c08581b900d602bc2db858f07f101365998025001227c41e9404180822cac01280090006079c5998add166213d45238af70b720c6c24a8871010611cc3b740418012009459989f107a500960128009165601d400240258006076459583490082002475f8de31cd6334c2638b2b1ad6098c282818106561874252851508fa0fa420b885501ea39cc5988009009a3db400181e103c61e1c10082031df62ccc57c814f1d7e2cbc0f3848d06fe1134022841f011e09643b782cf07820fbc03380250fba10f2020c00300821e2c18e83170f090106595834900122ccc04c844d165e0dfc75f8de31cd6334c2638b2b1ad6098c282818106561874252851508fa3b4c24686391e7a00241f4841710aa03d40468e730a32053c5988b33009a3db400181e703c2078c3c38efb01721f5c23f8f4d0fa6096457b81f300823d747af84d500cd0236769848d0ec5013659780031662078402640779da6146a001c003001201dc0028b2a80ef000c004807596662c542ae84470ea21d4c150406d834e19d2001c00300110116315804480d3))) (q (q (ReplayFast.packedGroup 6 0x9e402d400580a60074002811f1661016e04980bc80a7014c002811f1661014e004806d1661014617584011489013e0048011002e0c8c39d404d80be2cb2022c71d018208aa021c0bb00b6150201ec7cd166500ee1118b32807300ec0378b2e80672cac6b58777008900ae00e8682803f01cc4e48100803700ac598811f000a0534004804d166200f47358285023e3cf46d28d5710fa03340c087771bc618ac0a7803900560cac01982f500a6339c0a380f1094a145402881e703b2001403a80711b723bec06b804f0efe264414f80830b2e231c4d2815101ba39fc27f8a2b0036002446381e703b2053c06b89910162020411285cc8037006c769806b11c235ac429801f0f121a8c3b18903015623740218edb06fe0a9a041cb2d014619ea040c45d13ce2cb40a887870f0a0e4c03f4051829e02ba019c02b0012035c06380a080572cbc056801c800f22dc003401d800e2cbc04c80510176007413c87e50e4a10dc04e8b31010e047c2bb80810882213c019802b041a05e407580df020e02dc0888b3d09fa063c0dc8b2a80a3001c0288099010e2cc2028c007165e2cc408f808300a20214596409986fe2cba045c285036e14aa023c85d008e1a4c1d040538026026200ec053003901de06c808a80cf036403b400380ce000a005c0c7001502ae0558b3081bf09e407b40ad815a0022028c051000d00de067803681bb09e41ed40b5918e29a405a40db8e8e264205fc0c7017d03660b2830081ab05bc49b40d382ba0bca05fc0bf04bd033e029801c800b001459940af815e2cca063caf71665002e0058b32818b2c545994085810a2cca058c0b11665030e1fd8b328183127c59940bf90ee2cca05ec863166502e63bc8b32816b10bc59940a5817a2cca04dc3a31665025656a8b32811b2b64599407596162cca038cb0f1665016e4ff8b3280ab00240298b3103c61752018c66100621fb2023c6610db21fb2018c1c3099d009647c8b3280430354018401b838a07c44988046800b2cac0028c0901dd00160108953000a035c77d895b12b20e6445b867703c219ec02a805b120635ac6f1800500a63694168807105de001445b81d91b72014c6d280710e5e024c59685971cfe39ac0f080d70cee378c0598a2b00362cb453482f914f210ba00dcd570ff6006c67380250d45016e1cc895300b6001445b809301ae19dc0f0867b03b236e46f180531b4a01d41a48ce680eb2cb42cb8e7f1cd61264066802d065618cc03584a501e2027c6b5405b9df6185c1a4809500422cc44a9800507323b4c4ad895919ce016a012c853004901c604f834919cd006e046801a80d72cb42cb8e7f1cd63b4c515806b00ea1234060405b81ae19dc45b81e10cf62cb44f880a516162c3c04d88b70126035c33b81e10cf607646dc8de31aae1dfc0a3829f0086214c6b54043829e00e4596859700aa39fc73580531b4a09e477d80b3003e16643c48043008e06e40d98aaf11ba3b6c581805b1d7a26143928441148a11241214043965a39ac498892f00e207c4021409580422cc479e80aa80cf155c2c0822f14d6019c0c1402180422cc44a9800501ae09e459586f115ee025416281691322198c1cc869b165a01fc4ad895900aa1174027822314f22aa204acaf70f862c544f8854080432cc427383250646254c002831f0e1a02544ff8953000a0e6434d8b2d12b6256443686950702184c010803f0e11025619283230f0a254c002870d181202bc04a40b38eee2caa057cb15126d02b604e805304ee2cc44108577006e1edc0ac40a7864e2cca052cb3303ce2bdc2a040a380fa0b02050cb3313e2150434186628133003400a80ce810709e4041409596662bdc0bb405181ae01445d3858680a3035c028404d80a6007200dcebd165e3b4c3b1803b0796288c026801b1cfe07243c381e9136d010625b865900ee01041804039807206dc06c409381ae10ec089408780a62cbc063894d059e1e12040cb2f059e031a036c0d700a609e4597809d086e0dfc2c3884f006e0ee41e7806c806f078453f4031864a05b4018402d830e06042d28da50199008627a88c88013002400ec01d165e00da00ec01d0d1a001c1b78002803b001c001801d165604ac598401d804200b4596800508d602044f3801c8043000c0038313165e00145988577004100b60018935005901363c48ed30099020e5358a6907b501ee39883750771019e01f888080a7014c595404182ca010404a4065863e0ee2031c6e505790136026813d1da63af45978763033211640f8404d9d7a03d43c48ebd165e1d8c0cc829b03b9011e3c989970e550116429801e8087291446e873300c500ee3f58635035100de599800513e21ecc1d9402d800a23b45974005800600b45968935000a002426e8b2e800b0014001802d126a2cb2002c003000e00b4596830d1656054c5978b310012001401d8042805b2cac00480050006001c59884f302d20c4c01682d70aee00dc1b7825106fe10cc0978047102e0114071844f0892082c13985b301da27d2016cb2b000e000c598816916660c4c4f88009000a1ecc57b8b2f15ba0fec01d85b9008625640164043800e000c18984f302d227043ae840b12fe065c07089f48077001c01d800280833cf42bc40378006001c189804706de038c003800305ae16cc25d402d89221eba012c789003f) (ReplayFast.packedGroup 5 0x2cc4036805b00262cb40008b2b02d20044309880301ae036c00280c7072611cc4638027017602fc01280310cce07540354001966200240068b2b02d2035c000804f0e1a1a0c036400180122cac0b4800d165e00840048b31165e2cac0b480111006004c596805b01ae036c00280c7002a000400b8393064611cc13f83b914d211744ee88c7039a15142ab802703aa010c33385fa80431a0c3864019801200ec22e803f0042031c06b80db00321fbc0068b311656002459780d702d2141c01a802d033e1a0c232403b8012008406380d701b600640d0852700262cb41b2804500761b1a022c013118e2cb201fc009018e008406b827901b600643f3866f001a027402781a7044e00dc5984019801200842938013165a003402d80d701b600140638b2b02d21c5c00c8437009e0dfc1a6872500ca1c343dd85450062184c41b8693040d00660048013165a016c38e87170e420084293800d01ae036c00280c7165e0304598803f179a184c11582330b6600640728047118e009a01fc00900422cac0638b310026200c02d87170a0e1c84293800d01ae036c01f8b2f165a1c7438b86610cce0e3c02680451022170c2f986bf0e5628d438f403f8fda00d4016845d0a8a039201ac009019e0a2c06b8279002a078c04883970356084c02b8060805b00242d9806f00fe006637f82c100322cc2010c4e10021004e002814d00120c6c06b800d002601a2008c00903ce0e9c49b400f8a2e2caa006c081006a00345958151001100365958009064a003400880811006165c00780d11d7a39ac77d8e7f00ea016c0678da519ce12640668db9005a00842f581f116623cf410f862d0c6616c4470855b0d06378c25280a90ec6240c0d78d6b013e1cbc51180791db6237412d8077011e15e42fa8f4c806b2cb40178517165500be0048b2d089a035c006801100be0c940b88083166219040178009006a2caa017c5ef14d200bc03e8b2a805f002400280c7011a0254596817104622cac4718059005e0fb44598361007e293c0388a3b057207dc47a872b05ee0294042821d00c6117c599406380c625cc4bd8535100219742e7408595722cca041c005018e1dd2040c00900220c9400780d1165d01d600483250022003c01480d1165d00a6004800d002201d406a813f027604f41928171000a2cc43208b2b014e200c5278a3b020618043dd8b2d0a6a00a203ac005029901ae534806a80b72cac02d802b0ff60022039cebd0a3a25f430183ea80df0c8c33a816f003101ae1c786030e55016e02d86830f4a2caa02fc00903ce0e9c06a405b80122cbc06488f280270024009801703c20352029c00901ae)) (q (ReplayFast.packedGroup 4 0x1af43308002802729a4039401180122cc413c800b1d7a027401b843701ae01ea005cb2b001e0024000801d1e7a2cc40678da500b6339c24c80cd016636e40058efb0022002c596800100260004061801c8027004c3a18a790169004e0058b2d0002282c00e804b01820be2008cd57003600ac08f814f028e3d346f1808b0c3a129402480331ad602a403c8853003e00e42cc88e11206058402082870836019c39980510111003e0038005018e238c02983ec8017002400580d710b619dc0f0878700f601a40798166801b002406b814f02a2008c4bf400b800200aa003c3a703ce00040038b2a8003002400081e7074e034a000c00900023b4c005800d166201b400480011da6002c007869b165a18342f8400f8012000476980d701b602e4005866d000a031c1c489a90d362294596400d8012279c3b2400b80120004769866d01ae036c1c9837f072e017c59780b9001a279c005800900023b4c5d88b31072e0dfc06b80db0726017c04d8721005a00a4597400b914a002a006c00900022ec4598839706fe3b4c06b80db0726017c04d8721005a2cbc596800f005d0006598815d003213d4000832308e613a2000cb2b0012003406b800102ba032c4618785138200440028191018a07bc1da8054800300240068b2b02d22cc403680210012) (ReplayFast.packedGroup 2 0x30d060002001c009003a01b459840019656000400481d901ae216a000c0010056000c0088b2c80072cac0078b2b001a0024067800b1d7a02740638001000a001c3ba857b04f200745988013023e083400d814f118e147406b834d007a264404b805d0e16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900400200000804000a000000004040000088000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900400200000804000a000000004040000088000000820200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900400200000804000a000000004040000088000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 87, 91, 114, 122, 157, 159, 174, 183, 205, 218, 228, 231, 235] 0x8900400200000804000a000000004040000088000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
