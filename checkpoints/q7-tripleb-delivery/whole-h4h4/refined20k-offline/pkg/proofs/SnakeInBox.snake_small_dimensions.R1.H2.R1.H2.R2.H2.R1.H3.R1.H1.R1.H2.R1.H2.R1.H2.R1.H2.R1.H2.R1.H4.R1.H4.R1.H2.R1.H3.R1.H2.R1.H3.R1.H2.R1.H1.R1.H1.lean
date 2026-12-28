import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1576a7290)) (leaf 0x14227c4b81f)) (.fork (leaf 0xba14426845) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642a819) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a6ed2a4)) (leaf 0x1622a453889)) (.fork (leaf 0xe616c2b853) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xd619c31823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1656c3584)) (leaf 0x14227c48821)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfa1742681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744688b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xbe15c29817) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 47 6 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 57 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 51 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15e6b5568)) (leaf 0x1be2fc4f81f)) (.fork (leaf 0xde14427847) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x13224444809) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1568fc)) (leaf 0x1622b45588d)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d432835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca354648c5)) (.fork (leaf 0xca18c22825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1141f5)) (.fork (leaf 0x1422644b889) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x16f6d729e)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xe214426849) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61dc39863) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778b1)) (.fork (leaf 0x10d18f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da39452865)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x87)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 49 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 54 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15aeae292)) (leaf 0x17e27c4b88f)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b617c2d853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043c871) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1816fb2a8)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xba1642a815) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439835) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c631461883)) (.fork (leaf 0xd219431825) (leaf 0x12689c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1696cb594)) (leaf 0x14227448821)) (.fork (leaf 0xe21442784d) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646a899)) (.fork (leaf 0x1021c434851) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10f1ed)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f470881)) (.fork (leaf 0x1422744d895) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 48 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 52 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x161ebc576)) (leaf 0x14227c4e899)) (.fork (leaf 0x19e13c25847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3582f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f22e45b839)) (.fork (leaf 0xfa1742d81d) (leaf 0x120890))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d638c5586b)) (.fork (leaf 0x15623445883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2b3)) (leaf 0x1da2c45688d)) (.fork (leaf 0xbe1642b817) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1b432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x151872)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xae15429813) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xce19431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21642b819) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21c434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 50 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(start h 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1596ab292)) (leaf 0x1be2fc5089f)) (.fork (leaf 0xba1442680d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b61742d84b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043f879) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17def42a6)) (leaf 0x1722c454889)) (.fork (leaf 0x1a61cc2b853) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1686c929a)) (leaf 0x1c22844e899)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2781f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1622b454831)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc778bf)) (.fork (leaf 0x17627c4d81b) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 48 3 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 58 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 52 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x160eba296)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0xde1442780f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ba35462855)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742d855) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19226444809) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1578fe)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d42a835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1131c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1508f0)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1a214426811) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b855) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5702e)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 50 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15d6b3564)) (leaf 0x1be27c4b81f)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea35469895)) (.fork (leaf 0xda1ac3282d) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x184f022aa)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa324628c3)) (.fork (leaf 0xda19431825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x16c6d129c)) (leaf 0x15629451883)) (.fork (leaf 0xc214427811) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61d439863) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x20238460881)) (.fork (leaf 0x1ba2844e895) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 49 4 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 60 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 53 6 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x14c8e8)) (leaf 0x14227c4e821)) (.fork (leaf 0xde13c2580f) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742a84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15626c45883) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x2bb)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1ae1642b847) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39857) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca19422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1776e72a2)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xb615429813) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c61ac32863) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x17a2d459835)) (.fork (leaf 0x1b21642b819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021f43d875) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda13425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4d897) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(start h 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 56 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x149862)) (leaf 0x1be2844f88f)) (.fork (leaf 0xa21342280d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x16e2cc53837)) (.fork (leaf 0x1b617c2e85b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x153876)) (leaf 0x1d22a453889)) (.fork (leaf 0xe615c29843) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619c31823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x165ec4586)) (leaf 0x1c22844f821)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xae14c23817) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c71863)) (.fork (leaf 0xee19c2b837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 48 0 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 51 7 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15eeb656a)) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0xde17c2884f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21b42682d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1822e45b899)) (.fork (leaf 0xc21742d84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19224444809) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x188f0a2ac)) (leaf 0x1622b45582d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432855) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10e1c5)) (.fork (leaf 0x1ca19431825) (leaf 0x12781e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644a889) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1706d929e)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0xc214426811) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1822f45689d)) (.fork (leaf 0x1021842c851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11318f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1762d459833)) (.fork (leaf 0xc21642b855) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x4f01e)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 49 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 54 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14a8e4)) (leaf 0x1be2fc4f897)) (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b235469855)) (.fork (leaf 0xe21b43584d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d239c72869)) (.fork (leaf 0x12622c41803) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15587a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xb215422815) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c634c61883)) (.fork (leaf 0xea1b432863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x14e8ec)) (leaf 0x1c22844e821)) (.fork (leaf 0x1a21442784d) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23544c859)) (.fork (leaf 0xee1d439863) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1101b1)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021e434839) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce19c31847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 23 1 1 (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1626bd578)) (leaf 0x1822844f89d)) (.fork (leaf 0xbe13c2580f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c63857)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1722d454839)) (.fork (leaf 0xc21742a81d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2b7)) (leaf 0x15a2944682d)) (.fork (leaf 0xee1642b847) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762744d893) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x176ee62a2)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0xb615429843) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39853) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16625c49883) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21642b849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a432829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 50 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(start h 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 56 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x159eac556)) (leaf 0x1be2844f81f)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61742d81b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043f841) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x154878)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe616c29813) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439865) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea1a432863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x168eca592)) (leaf 0x1822844e891)) (.fork (leaf 0xa213c26849) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b899)) (.fork (leaf 0x1021c437851) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d857) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10f18d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1622b448831)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e43b875) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 48 4 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 52 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1616bb574)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0xde13c25847) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742d84d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11e23445883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x18c7112ae)) (leaf 0x1622b45288d)) (.fork (leaf 0xbe1642b847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1a432825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1736df2a0)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xae15429843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619c32863) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e638c69873)) (.fork (leaf 0x14224446889) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b855) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x79072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 50 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 55 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15deb4566)) (leaf 0x17e27c4781f)) (.fork (leaf 0xa213c2580f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1b43582d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c54869)) (.fork (leaf 0x18624c41803) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x185703604)) (leaf 0x1622b4558a5)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca354628c3)) (.fork (leaf 0xea19431845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14f86e)) (leaf 0x1662ac51883)) (.fork (leaf 0x1a214427811) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1be17c2b81f) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x85)) (.fork (leaf 0x1422744681d) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 49 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 60 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x164ec2582)) (leaf 0x1c22844f899)) (.fork (leaf 0x19e1bc27847) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1ba1742a84d) (leaf 0x121812))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2bf)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1101c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x152874)) (leaf 0x34c2d8570a814e28843026)) (.fork (leaf 0xe615429813) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe619431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2644a893) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ea2d452895)) (.fork (leaf 0xf21642a849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de39c53867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f897) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 51 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(start h 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x157ea8290)) (leaf 0x17e2844f88f)) (.fork (leaf 0xda14426845) (leaf 0x12222408809))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc35863) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1b21642a819) (leaf 0x11d88a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021fc3783f) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17aeee2a4)) (leaf 0x1722a453889)) (.fork (leaf 0xb615c29813) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x10d1bf)) (.fork (leaf 0xe619c31843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x165ec4298)) (leaf 0x1822844f821)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0xde19c2782f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc217c2d81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744888d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xee15c29847) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x110a1f)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 47 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 57 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 51 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15eeb6294)) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xa213c2380f) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21b43282d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x15224444809) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1887092ac)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21d42a835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ca19431845) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x16fed829e)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x1a214426849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6585b)) (.fork (leaf 0xf61dc39853) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842e851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4768e9)) (.fork (leaf 0x11018f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea394628a5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4e01c)) (.fork (leaf 0x17a2744a81d) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 49 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 54 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15b6af292)) (leaf 0x1be27c4b88f)) (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235469895)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043c861) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x181efc2a8)) (leaf 0x1762b45588b)) (.fork (leaf 0xea1642a845) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1d439865) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1a432863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14e86c)) (leaf 0x1822844e821)) (.fork (leaf 0xa213c26811) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235464859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822f45d89d)) (.fork (leaf 0xbe16c2781f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e27c4888f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10e1b1)) (.fork (leaf 0x1ae15c23817) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e434859) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e470881)) (.fork (leaf 0x1ba2744d895) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 48 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 23 1 0 (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1626bd296)) (leaf 0x14227c4e891)) (.fork (leaf 0xde17c2784b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3384f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1822e45a899)) (.fork (leaf 0xc21742a84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d632c5586b)) (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2b5)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1518f2)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1a615c2a853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac32863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a625449883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e62dc59893)) (.fork (leaf 0xf21642b849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf61cc3583b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21a432849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 50 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(start h 2 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x159eac292)) (leaf 0x17e2844f81f)) (.fork (leaf 0xda1742680d) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043f861) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e6f52a6)) (leaf 0x1d22e454889)) (.fork (leaf 0xe616c29843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x202304588a1)) (.fork (leaf 0xda1a432863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x168eca29a)) (leaf 0x1422744c821)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1762cc4d83b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10e18d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822c456831)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da39471865)) (.fork (leaf 0x106a0b) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 48 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 58 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 52 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1616bb296)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0x19e1bc2884f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea3746a895)) (.fork (leaf 0x1da1b43284d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1922a444809) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18bf102ae)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xb215c29817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1942a835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x172ede2a0)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xb615c2a853) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc39833) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619c32863) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c2a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c718a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 50 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 55 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15deb4294)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0xde1442784b) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d239c64869)) (.fork (leaf 0x14624c41803) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1857032aa)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1aa15422815) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc32835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x16ced229c)) (leaf 0x16629c51883)) (.fork (leaf 0xe214427811) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61d439853) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 60 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 53 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x164ec2298)) (leaf 0x1822844f899)) (.fork (leaf 0x19e1bc2784b) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2f45d83b)) (.fork (leaf 0xba1542681d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2bd)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xee1642b817) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b62744d88b) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1776e75cc)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xe615429843) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe619431843) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea2e45a895)) (.fork (leaf 0xc21642a849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de39c63867)) (.fork (leaf 0x1021f42e83d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4b88f) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 51 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(start h 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 56 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1498e2)) (leaf 0x14227c4781f)) (.fork (leaf 0xda1742884d) (leaf 0x15222414809))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b61742d853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043f87d) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1538f6)) (leaf 0x1622a452889)) (.fork (leaf 0xe615c29813) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x14d86a)) (leaf 0x1822844e899)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646b899)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc217c2b81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822c4568a9)) (.fork (leaf 0x1ae15c29847) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b68f28a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 48 1 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14b866)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0xbe1442780f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1822e45b839)) (.fork (leaf 0xba16c2a84d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15226444809) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x15787e)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1d432835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10f1c5)) (.fork (leaf 0xda1a432825) (leaf 0x12789e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x150870)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xe214426811) (leaf 0xda19426845))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc31833) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xb215c2a849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea39452865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1de37c6784f)) (.fork (leaf 0xd219c32849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5602c)) (.fork (leaf 0x1ba2744681d) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15d6b3294)) (leaf 0x17e27c4b81f)) (.fork (leaf 0x3303605c0a013425044) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1aa34c62855)) (.fork (leaf 0xda1ac3284d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e23a473869)) (.fork (leaf 0x14622c41803) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1558fa)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa1642a815) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda19431845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x16bed029c)) (leaf 0x14e29451883)) (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1e61dc3a873) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239462865)) (.fork (leaf 0x1021e42c839) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ce19c31827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c460881)) (.fork (leaf 0x17a2744d81d) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 49 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 53 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14c868)) (leaf 0x1c22844f89d)) (.fork (leaf 0x19e17c2784b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742681d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19623c45883) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2b9)) (leaf 0x1da2f45682d)) (.fork (leaf 0xb215c23817) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62744d893) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x176ee65ca)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xe616c2a853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619431823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16626c49883) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642b819) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21e434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(start h 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15a6ad292)) (leaf 0x13e26c4b88f)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2981b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043e879) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1548f8)) (leaf 0x1762b4558a3)) (.fork (leaf 0xba15429815) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21d439855) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x18e31461883)) (.fork (leaf 0xd219431845) (leaf 0x12681c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1696cb29a)) (leaf 0x1c22844e891)) (.fork (leaf 0xc21442784d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c436869) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1822f45d8b5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x13e2444788b) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e22c456831)) (.fork (leaf 0xee15c23817) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43b869) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 48 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 52 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x161ebc296)) (leaf 0x3785f0a013e2684b08e)) (.fork (leaf 0x9e12c2380f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2681d) (leaf 0x120810))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d638c6586b)) (.fork (leaf 0x13623445883) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x18ff1862e)) (leaf 0x1da2f4588ad)) (.fork (leaf 0xee17c2c857) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca1d436865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x173ee02a0)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xe615c2a853) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xce19431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x16224446889) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21642b849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 50 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 63 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 55 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15e6b5294)) (leaf 0x1be27c4781f)) (.fork (leaf 0xbe14427847) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b616c2581b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de3b4758cb)) (.fork (leaf 0x18628c41803) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15687c)) (leaf 0x17a2c4568ab)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1141df)) (.fork (leaf 0xf21d432855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca31461845)) (.fork (leaf 0x1ca1d432863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e27c4b817) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14f8ee)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xc214426849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfe17c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x114a27)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1762d4598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce19c23827) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 49 6 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1656c3298)) (leaf 0x14227c4c821)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742a81d) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15a2444688b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x63e)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc33837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62744d81b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1528f4)) (leaf 0x1101a7)) (.fork (leaf 0xb615c29843) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31843) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1b21642a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b635469853)) (.fork (leaf 0x1d61b435863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x14620c11803)) (.fork (leaf 0x1be2844f897) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 51 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(finish h)⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 57 1 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fb21c0c89516790dfe5058168847b08f45f4437d8f622a54537437b8fda327c3f54379942223cc3db877886ef281c5468a7486eb2fac4778baf12150dce507816886df23bc5f6436d834a1b621b5c3e107b6059a1b3c5bd0b8a02c42f3816a86c72fa40d0863903e90a761f5829c86bf2fac5d8890a86bb05cc473886710bd0d6e5c78b7286af2f8c19e808d023d0d1e0b988671122217a19cc25f06650c8627584e702d50c5e11b8be8861b2fb45c18ba306050c1e5c78b91093d0c0e5bc8bec86032f8c04c833d023d0bf65608ac302d10bee5d68bec857f1fc45f142bd950a2a3c5fc42b794fa29e45fc42a18fea2f8a14ec3e502cd0a6e23c847502cd0a66226845302d50a5685790be83ef07dc77c428b83ee3bda144c1f71de90a1e0fb8ef2850b07dc77841a983523822141c1a91c0d0a060d48e0484ff06a4701427d835238020d9c1b31bf509e60d98df884e706cc6fb4271836637d2137c1b31be506de0db8ddc84d706dc6ed4265836e376212ec1b71bad096e0db8dd48463002c6e6422f83d635d2115c1eb1ae508a60f58d70844f07ac6b74223825a354a0f2c1e51a8508860f28d4083cf079c69a41ef83ce34ca0d8cd2503de06c468b421d83de344a10ccbe10eb9085e5ee8746816f2f7c05b404797b6011a109ca6d197229c2101ca07151a29aa100c7c7129907fe241816683fb18dc0fdc3c1087d026e04d816683f33c341e18f0e83ef3bb40008eee83eb08cc5f441f3958e2b240b441ed881e018420b41e997ce230464988be83bf352c04e8d4c816b1e7c05a8bea836f37440b98dd2836737bc6f881a397d2068c43d8bea835f377c61e8de0835b382c70681ab83ae2fa20d4cdfd02f237fa097cdbd1b76363c61a8d908017002c6db8da4801707cc09781eb1aee06d46b481e91ab207946a481ad035606bc0d981b70352002c85e90bb19b1002e0058ce6835306a467a41b7836e33fa0d9c1b31a1906be0d78d1c835706ac69641ad83be34ea097c1eb036a04b40f281e71b1636346bd8d751aca359c6ae8d551a8634d40f681b1035a345468b8d111a0a04bc68141ed9a4a34840f641f383d606d40968da11b46363c6c881f11b0e35d46b38d531a9630746a641f19b22363c6bc8c2d1af507be0f78d0102de340a0f7c1ad1a0907b64078be483d735ac0ba8d6c836b04b40f48d56825b07ac0f681b5036206b46938d291a42345468b8d111a0a04b468141ed83ce34da0f5c1e51a8907a60f481e703be34e20f4c1e51a8d079e69780031a61079669e81711a7d077e0d581b51a5506ae0d781ab1a3506be0d981af1a1506ce0db81b319f906de0db81df217642e466b41df801633920dbc1a919e506d60d581b11a3106ae0d781ab1a1106be0d981af19f506ce0d981b5217242dc66a41b58016338a0d9c1a919e106c60d581ad1a0d06ae0d781ab19f106be0d781b1216e42d466941b1801633820d7c1a919dd06b60d58cf7035a06bc85990b1199d06be0058cdc835b06a467541ab835606b485a90b319a106b60058cde835733b40d4cbdf19d1002e5ed8cda80130024648800a834f0024647800a834b0024646800a83270024645800a82f7002463f800a800f0024631800a800b0014604800682f30014603800682eb0014602800680070014601800680030004600800282e700045ff800282e300045fe800282df00045fd800282db2f845ee8bf482d72f7c5ed8bf282d32f745f08bf082cf2f6c5ef8bee82c7002c5ec800882bf002c5ea800882bb002c5e9800882b7002c5e8800882b32f1400541579776002a0aacb630015054e550800a82a3270c003414f9382001a0a6c9bf000d052e4c5800a8293261400541479116001a0a2c887000d050e44280068283220c003413f9102001a09ec76b000d04ee3b4800682731d9c00341378e72000a09ac737000504ce39a800282631ccc001412f8e5e000a096c72d000504ae0038721000904a6001871f0001049e001871d00010496001871b0001046600187190001045e00187170001045600187150001043e00487130015043600487110015042e004870f0015041600487090015040636b800881df1b5400440ed8d9e0022075c3d5000903a61e9800481cf0f4400240e5879e001206cc3cd0009035e1e5800481ab0f2400240d3878e0012068c3c5000903361ca800081970e4c00040c9871e0002063c389000103161c3800081870e1400040c186f6002205fc375001102f60db8004817706d400240b383660012058c1b1000902b60d78004815706b400240a783560012052c1a9000902860d38004813f0694002409b82e60002045c1710001020e0b6800081030334002407f8192001203ec0c7000901ee062800480f3030c0024077817e0012039c0bb000901c6041800080df0204000406d80fa0002035c079000101a603b800080cf01cc002406580e20012031c06f00090186036800480bb01ac002405980d2001202bc0670009014e032800480a3018c002404b80c20012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xf12348cb4516a62cea31dc33d0671154631d80090aa21bac382468f97c61fbc64c82a08d1b29b46528a7484170cac624832e84132f9c1048c390415033e0ba80ce8d17244c5f5468992222faa343c8c317cd1a1600089968327064c5b24683834e1bf208fc11f17c51a063f68be28cff1fbc5f1467d82ea1ea205bc0b5016d19ee00083968cf305ec552467782e605da2b4c17b0ad119d60b880848237046c5f1411d823a2f8a090c12117c500be0b7802e847308e45f443d9800a0f620dcc179037108d611a8be8841f083c5f3467384122f9a03ac00300e908161028be68ce3082c5f3420d841a2f9a337c17310bd0b1e1638bea85930b245f542c5858a2faa165c2cb17d519b64608be68cd722ec5f34669834e2f1a333cb7517d919965bc8bec8cc700245e6466196e22fb232fcb7b17d919765bb8bec8cb72dcc5f6465990522f9232bc1710ef119564168be48ca7208c5f2465190562f92327c82517c909964138be48453002438241e784ca08a46e28dc7025e2f946d28dab1b2a079c326cd790f9635ea114c2291b49081e1038be68c9729fc3de82128c830fbc1fa81668c672fb45d788ef0a3918be1e38be68c5b2fa40ca82410479189623583210951188e2bb816680cb01940b545a98b52348a114c2291b5d0e361c690828c370e3484041df83be353a2b2c5651abd18465a98b3c8c1f0aac61f82ae8be741745ad905e8be3062405e82ac8bd73d7c22a8f608bbf3a4c4908e948bbb3ebc5228fb08bb72a445f245d9881e036420845cf9da607ac76845cd9d423a8c7498e951d0e317c73f45cb92162faa2e4c00108da15722dcc417181a104a2dbc3ab093d16d65f586c50b6702a416145b1864216be2358527094d08ee11d8be88b5b2e245c18bf88b572e441d585bc88bb0adc538436587561aac2de412397c6048c606811e86bf1b14161423183960cec198422b97d61e741af42238c7e070430941f19122225c0b441eb86ca2fac4bf8be4836f072c19541b59132226c0b441b382de1cea0d7c9fd13f205a20d4c4e909ca2fda096cf5f08ba3d8207dca6f197a29aa005c1af0b5606a40d981e51bda06dc1158223001604b40da81eb1b9a373c0f882311af635e46de8dbb1a96353407d87d117c508c66a98d67046235ec6de8d5d0ff22f92118cd751ac635cc6c48d9d1b4a36ca111c2231b0608c40978d98845708c4097822b1b3a36d40058dce8b5706b470b41af9c5638a42d58e19035e386a2d5c1e51bd209e4141826b835a38520f2c26b0b5608a46da81e50456367a2d5cdcb045236bc6d2422983ca366c6cc81f103cf06c46bf41e58362088c6c241b1845216ac2d681e503ce16a40d845ad83be35422d5c5651ac116a65f48d2100be347a2c7cedf000e3b822c6cf1b000a3c722c4cf2913aa3caa2c3cfe90ab23faa2c2d0530c5641522c1d09f034e4282117d0a7001242a2115c2231b1208bc2b281b51ac9088e115858303be088a2c1c5651ac515f616a809705550b0e1618bea8af70dcc0b489c714d515ce0cb824104750bd674982f51d2915b65f683850acf0dcc5b845659ab602d46ae45639b7636f4428884b02d91586236839f094d08de5f68b7916f6283c1c2423397d208cc05082368abf05d40b5455d87720fbc1cb455b97da27ec2774557939a0df22a9c7431185152600083e30a91153e5a58b368a930e841cb4547967a32ec59b4543a06e17c481c45418f5a1d0439d45378ffa0afa234c1a3016a2424161446388d2118c0b5419997d61b140cc848f97d6123c292c0a902d506665f58199092114765f68b71197e2de20ffc47f03fd0b361668bea8a2b01cc03b82a88a272fb45d68ab916e1035626b80d509b914465588ab302d1141645e8be68a0720cc0b644ff84c2098c0b344d5882e07b42e285bd01d61352277cb8b15522dea26ac0b102d5134e30a861b17ed133e3f98be2899b307c15644cb97ce0704261cbe7030a090410644bf85a6061415744bb8d460b5c15544b384c60212256c9c9139e05a2255c5e70bd205aa24dc0db01be059a080c559089103be002810101de0f6224cc2990821125e195833518c22532248c2d30595123e16182c9014a123616a816a89172d341d5840e891340dc58a9038890f294c52a816c890b2afc59a44818552306415643d39196233c5fc40d397d20f4c31f8391087e08cc069847d814205aa1b9ca1106e511ee84286c9210d11de494892317f111be355849e88b7310411c4459957a2aec0b444399c8e397221bce9305b23a52219c835106e0f2a20cc879083110b635082ac885317dc5fb441f906a231c4c64419975e0bf45818cb5160d102e3218444880b21a442f4401a0ce064c83443fd98ae0caa1fccfaf09da3ec21fbd03720722c6c58e816c816b02d45f243e59f063e5a1ebcff702f63fe21e8d08907a10f5648a8bea87a718fc221438b8716424a1e8c38b21210f3e5878b0d17f10f363d887ee87972ea45d18bf887930cb46298328878f2f8c4ad87af0fdd05165f3895b112a05121e2cba912f62f320a2cbe7117a051445d43bd912a2cf21d7c7ab0ef10e563de8a708727128c63484a487232fa431f8316871f40dc2f59038871b41f4356907e871742340d2908e871323dc47a8168870f0bf45b8437f941a0dfa1c2c8f311e205a21bdc37b17c50e0e5f1895b0f5e) (ReplayFast.packedGroup 6 0x2fda3ccc36917ed1e467388e868cab00040b441478efe195a0a1c14702861a2a132c655193a09923c7c61904451e263cc86568f072f8c4188785057d1d7e3af8bea8ef7267c34c47798c3e010420742c7858e3104164477790ee1a2a3bacbe70ce630ec10747738752139c253453797c61e0429b83ae8ee32fac16981950e95071e0e381668edf0d8419a476d9126223c0b444b38ae215bc0b340dd89060374259476b82fe06ec33b47698822319c20a476797d60b5405482c6880b223c202476597c61e1c41882be8ec725543b0c89512991d7e3c9891d07ab0f54654868886a30d445fb475d8d921982128c24b04a20c823adc33d01c6097c19a475982ce13fc0bb475396222c4c0b64751971a196a104cbe7048a00fc104474f983e12923a5cbeb0596309c166445b97d2116c18b46ad8d5a196a3a4c89516922d02311c5750c451d1e5d78bea837f062c31483ab06ca32042dd40e1873e19ea019c03301c206fc0174745877e19ea39fc18704191cf601b872c8e770e8c33d4739848209141904737833619da39acbe70c52062c399c205188a081a398c241048a05aa397c099093d1cb61d58629081d12ce057808d096519c65f3803f048a19c2395cbe7069605fc103472997da2e2c557865a83b300d40ec802e8e4f1f0432b4725956a2adc0b446f393a629aa36dc3f91f791b6680b9028850f402c7ef82868daf3ed47e446d584e23e92369cf8b1f491b467c58f9e8d9f3d947bd46cd9e763d3a2c7cf3b1ea916262c785888d973a6475646c19d323aca35ec27d1d051aee7368e828d7339b4744426f84de39720d6c1ad1c711ace70f8e388d6306b4719469d9c3e38ca2c3c5870d3a1b6c80645878b0e406234ec69d050e1b647f0469d8c921b5c7e54649850a1b547db428584e21b4c7d0427184e21b447c6427184421b3c7be422183f21b347b341f983f21b047a841f983f2088413882851e0507e60fc8f3c8443161411086bd1d8916162c186bb1d5d160e20f86b91d35107e13e86b31d0909f613e86b11cdd09f6137869d1cbd09be12d827d1c91096e0d6826f1c6906b612d81ad1c41001e4b28007083d02160b880db011e09dc0424419824a045c20c440197861d8a024c649009102e636580b8836306c437941ef836236ac0f785851b85096e0d8825b0b0636b21c6c40107191ba620086e88dcb1b943744723a06a4112390d03320891c7e81a90428e3b40cc821471ba026409238cd01320451c5e7ea828a8e2b3eb47e147139f563f0a388cfad1f811c3e7d58fc08e1b3e0c7cc470b9f0a3e5a384cf5b1ee11c1e7ae8f708e0b3d747b9470385023d1a2c6c58d1e8d07de75c81f68e033aec0fb46bf9d761afa37fce911d491bf67478ea48df73a4475346f99cca39e2005c00b1ca91bd60058e528de736ac12d41b18de606c46c046f39afa365a117d097045d0a0e84a822e84f3425c84d426ba12a426a0f2c1e51c7908760f28e3a801707940058e3e83cf087471141e58de609ac141827903ce07946f546f3843a389a378c21d1c4908be84c822e8717422c1c5438da0f60e32374d0790719186e83b861a8dcf41d430d4401a0a21002372d04f080116a682685a88dbb412c2d44565a09215922c3c6db20110a2e7f3828a85133f9414443d79fc60f5c2c38ff087af0f5c7ff46db8db21b6c7ee85871fd91b6e1eb8ffa8db33f1c36bcfb30dab3e74369cf890da33de4367cf630d9b3d34360c1f91e710a0678482808b1b3c2c140427f9e0e09fa139cf0504e51626780827083f30a142c4858d1dfe07e4788458d8b1a3c7a2c4c5891e5907de76681f68d7f3b3c0fb425d9d9609722e7cec904b9089e76382268b1f3b0c11042858d7a0a142c78ec10b9e3b522c7c58f1dc51af675586bb9d2e1ae674086b39cd61ac672d869d9c8a09f6718826f835a387212dcdc103dd06b62c281ad04fa09bc6f18dbf04b506b60d68e0e8b0b36a42c1cd7d1b25077e68881de852b343c0ef422f852a08bc2c190a4845f08bc8564295852a16142c190a28b0b08bc8554401880241942c2905a8803100483745a98b52418c2c290588b53100483645658aca41842c290568acb1004835428b8516161c7fa428b87ae400a144c2890b0e3fca144c3d720010a1e14385871fdd0a1e1eb8ffc85030a0414381f91e310a1e2c68f268503162479a427f84fe0a040fc8f1685031634792427f8b123cca139c27304fe07e478a427f8b1a3c8a139c5891e6109c6138827303f23c4a139c58d1e4109c62c48f2e83ef07dc13885cf1db909c62c78eea84bb0a2c12e85cf1db509762c78ee8844f0a2411385cf1db1089e2c78ee684430a1c11085cf1dad08862c78ee4843b087414081e71bce09ca10ec1ad1c2507be0f7827f04e209746f241ef835a38420efc2270aca077c11081ef043a16a2317c74500862f8a0f1cfd90a7a3f6a0f0c1e103c602cc24c454183e212b40b487550a81074601a8037007218ba0bbc17303a2066c0bb469b8676062c15646998002271c4da89968abb00042ae45ab82e615c40c08176899b2e342d5435585a6061426684be834f069c1aa86fc8d2f05bc2a0440582e6101234ac171015e0212259c171096513be2778bec89232fac0ca8490872f00041d0856f072d06760b981cf033a05da349c00917990ebe0b883ae86f305c41bc43c58012))) (q (ReplayFast.packedGroup 6 0x3a1c74e47a391061e8a2b9c57317d10dde1018ca106ed24ee1228210927329d46508a6a926f07cc4e88684891b0b4c246493581c6215a499ca05141205a23f7c39f07b61fba498c035081d173675185cd1cfa3a1a0fec3df03f909ee13d8660925f2aa43a98b06925311146358442924f2fdc0d486a30945248e1dc846d0e7524865d684ee8fcb1f942e5816c923f27ec53f8a6c903f14f440f4429a06e40e42a18428923b104c63284108933185c24c45b78a7a29fc2db48e58bf205ac58d88e4923714f453849199106407a48bc63f03e924561d2816a92273194251491189ba31ac26d490f894e306c25047bf936e1efa486c53b0132128a485c53d18ca1a0404e84a092132fa402a863f0886019c1c8490794e2084c080490591c62e3c5be4901800613d40b548ff8532105a24cc3df093123f60c182a691cb000c0b648e18756135246ac9b70d0915ee1018a8d139a15ea469c17f11a30d2c15348c794d61bcc4e88388918b00f40b548c38946129c048839f02cd230604b84a2917f1f2c5f248bd8f861e2245dcbaf0cc1046e08d80790239203623580e30a9620323a7c46d073e1d3c2b045039062140a183c3ab060d22d61d58617081d22c610380ab0ce522b65f68baf046d22a615380ad0555229e1d28416914b272c060489f97c61ecc15f489d8c2e0d92446cbe70316222e01b81c9040d0e1e5f68baf070d216e0978da4903f103463884148e2f1c5c24e479f8132216c355871798ea127a060ca950f8e29aa05fc0c1017e0c5a0f3c2951c5e2fa45f38e1b0fa6079c71b8e4a8be717cc3cf41e383c61c5a143c81f03c60a1a2b2c5f30ac9161e14a881f03c6077c2f2858720590f5e0f183d68de30a5437845898bca1622139c5e504e5160e14a81df0b063aca13fc5e504fd1c0e2f28702843b0a5410e4889852a079a0d6c1df052a06b20f2c29503c909c60ef85e5052a09c47cf41f9852a17940ef81f88d7b0a540ef86bc883f0a540ef841e850b077c2f28295050908860ef82950bca08847bd46b183be0a543584585852a077c2c2488783be0a542c18eac84df0a540ef826e84b70a540ef825a825f0a540ef812e84fb0a540ef827d1d111be600586f88dab0a542f281df0da91b962f986e4871b17cc1c646e98be61ba22d4c5f30b511b762f986dc8e37207c38d4719903e1c62144c1e305110a2e0f18fd70515221640f900e9107207c80848818f862844535487f840e0174106487d839e074c0b3487b8756149c235849e90df0cc4619833283b7076c0ee816690cb2f9c3148207008201141bd4861886e3a8242fcb43168e2fe22b4c84b0ad22fda343cbe70d0e329c282481d97ce01041a587348d7f11ac190839289ef3a4c1798e9489e313c427b8bf68b1b114c01e841484bb17940f1881f0be62fac73f84370d763a743608eb704ba1afc13f858d1e861c247ab83e51eda1c3c7c087171f261c647d3871d1f7a1b947e8838b0512207480883d1203e1b9c817903f0db921761f183e902cd216e04c86ab093921665f688ef1762198242bc33d04152156295839290a736f441c8dba83df3e1c1fc81ee90a307541b08330909f077c14a8e2f04dd2136557865e9097113c2288bf690930a641da844882432f8c08e8c190241211e5f48361034208ea3dcc6ab0f7120f61b08332907717ac7b6482f9c821f4c4658be6905b207c0f190151e963d047a98f6f1f023e4c7d38fbd1fa20a24808901f1052406c80783d71f9a3ee47d18f8f1efe20ae2f58f68905317cc81887eb0e461ba436e882787161b9c1e8881c904b06d459a48238a9611ac26b48198ab22a5421f44c389860a6237ac3c30201002e14a86f5104638b441088190015208e10e800a90431f4c70c481fa00a2afc80342959bbe06346f041df903e077c3178294903f2f9c14a804503bd207684e822e9033079c0f248178f861e5c32b463797da2ebc55c83028a7f072c027c6370c2500c60278031005d14d629a853f17ed1cfe120873e902b14f4295868c88170f042054813975e2ae45be480f8ab22a44270414d829a2c1a406c52b0a45202e3e187c502d1201e0b4845910f20d1a09dc6590276194a400cc970cfd1fe641a883717f11fde5f288310f261962026c031009a00ba3fac797075d1ede5d587b68fe70e8c3f747f197d2016c5f486430342074c0fa47ef877619ea3f6c037005d021e0518086829b053457f445788ae05aa194c36106511fae81f9041071e409c81547e993321a123dcc0990f711f9e72082571c851f96749892b1d291f8e717869c8fc3189c3f045e38bc61a7c1b647e18d4a1a0a0f7cf8f03633e8c7dc412f836204bc0f74095812a1cc23efcf690faf3cfc7a9411f9c8223247214059823e016408d47d5812a13ac1c947d39c82092472144f99f5e13e47d847d1936205b23e0ce691ce11efe1e184e08f73062c153468983e21dda2e5ce93125e3a52243cfaf090e3ec20a0c6890282172a3dbcb5d0d251ed61f983ed02cd1eb613a827702cd1eae133826902cd179677d83ad1df9178e2f285e28eef2184337422b97621e7411581410d1105965f5891b0eed05866de8dbb02c205940b547a99f4e3ef2043c0870ce90ca60ea83288067016c01947a7968a2d2c5fc47a583e22cda3d1d01f0f4340bc81f479f8dca1b741c586e704d60f4414145e38bc6) (q (ReplayFast.packedGroup 6 0x2fa2116c47102cd0766239855918f224e20a8c47300e208b43e581670052260421f403980b62062012cbe50926011c2398a6d137e14f48238579107a1abc535824d0d0a0eb406688ef196618242ff86030c1626042388717013a026404b8be3081e105c14c8179004a160424a8a12804b00e41d685791336054458186230312068c01285bb017608e201cc26d0a06411c303860b0c46009c0128be906560d3c1f581d9005e00e41504495804a059a249c46b008d0b06156894b01660a62147c09d0541095602281b2849b411c1c2816f008e11c4311422d8ab2143c504835308e629aa07bc11901ed011e8238047045a03c40798622845b411c30380470c12152c293852281f30cf4071832a81eb2f8c3c38831099d03b62bf85810f95034e1568c1f055d02e61908a14816f27ec3d2404791de09b482386070c1217fc301860b0af22f945048be9016e28245f283530092011a05bc3c90656215c1b48359069e0cfc19d8be317ce1ec448f80b7017205bc3a0884b0d4613a44858577118502e650487b10092247c19f835906d223c41c2837314d629b42ac853d1096113c22884e9124e285404b8297051e0eb414c868507862064270821f045a03b40dc40b794121ec447988f1016e04640b788970a821d5a05bc38506e629ac53689810dea14f420b83ad126d017e1268255064101265038a9114d5011e1a98be914122f9413688dd11e6411c30485ff0c0615e40698a6b14da260429e89bf017228241a980d314da26fc29e8be911de09b482386070bfe113c2288453098628241a980d314da26fc5f2853d14d6156413688dd11e6411c30386090bfe180c3058579008e28241a98a6d137e2f9429e826d11ba411c30386090bfe180c30588970092113c27484eb0532017c24a849311520cf417b8a1680bf2fa4207862f0366017c11982f706d20d6442586a9134d01261d58a14808f0e1400080b708a62374477826d0a7a2fa42bc84e90642286c41e86af143a0cec17b823300522f8c29e85b706a601ac24a80f5081e26f407c8049008d02de50a83ad126e0f0c3df881909be00a4160806d107a059c357890d0106145405b80f489872f9c118833b06d20d6426584c30642025c25186a9124d130e5f381c10c3e130a05cc9290dea040402f80550766287c1908a1b01722f8c20b83ad0d0a03dc1c24a1f97d228245f288f3208e17fc2bc8a15075a20f434286af121a0e142518be3012e05ac05c80f783e21a5a05ccbe70676132a05bc0b7017203da50ec3310d060da41ac884a943715e419e809911521abc41e49bf91de29fc4df8be281a70d4c46e826d17d228245f288f311e2411c30485ff0c06182c4fd8373141e05bc50d88970aea15dc35583ab0c46126c0358be30942150434b85b709d6017c53787570ab20a6406982f71151286e478837302de27ec5f382090676132c190862300d60e4c63286ab0941286674982ef1d291d5e494891d0eae18bc0d94a1797c608cc3ab8696942b129460f84a6942715640fe4a0993a2274c1c249bf84da411c303860b137e0cf419549bfa08e036c06f86228f4b2e2c41e46ff96921e9237dc6ff0df63a4c74a8e8b1cfe317c73e496f93a62cda441c011002e07fc1dc854b09ad20f65f6865b1966197a38dc1d510791c660c1819c83c7078c38d428b85161c6a139c28b0e31089e1138272843b087472741e583ca394238dc8830e350f5e441902085030f5c7da8fce84ff09fc2f282811e91242613f8f44910b09fc7a143d787ae2212144cfd305111f2e07889be8c8f191c5f447b38f662f921a9c7cb17c90d3e1a78be706a625bc5f147c98f922f92069c90901a528160948ac7095a0eb4342492397da09b445d46418c82059c311892294031bdc19e80e303aa1dba3f9c54b0ab227b45f2447587da11d43f9490593f62412397c6ab0e5d2436357890c8e7f1cfc5f3484d909a2fb2115c22b17d527fe2b787f28ef72aac3bd49fd87d6076239dc56f077e1cea403c129100d22f650488bc91cb17ec472455d8aea11b41d1855c93ef09dc07884830d291f8629c87e093e715bc23f83bf0a9127be46f8867111e19ba417c82f1c851ace37886b28f371e043cd837893db29fc3d88a7093d3007c00c832093cf274c4e8816893cb2eb432f49a787be134c34189a693c72e3c32e49e1976219724efc57f0b02059a4eec8e30cb527665c58bec93af3f4414449c980b600ba4e2c33f066e2fda4e1cbed13a627060f98660937f03cc0b349bd8c5e103a4ddc9f517d921ae435866e936714744d6cab917d926a65f5836103360b324d3c84b082d26965cd866893470cf415548d981e219d2403c125022e236440349a183c61c624cfc05f17d1266653f8a70932f01cc03b82aa932b2f8c049812293272a9c5ac874893233ee44c7c8851f9a0f5a4c6ce4107a6390a12cce4104b2390a163c2c717d5262e03e8081055501e603c807f055526265f182bf1926133a4c3c9771299261629e8a7f075612724c1c021003e05845f1885317c926064e58a9514d525fe4e5893892f33d7c6398f608daf1b5c143497193a206d248bc4892056405480d47cf97d2075448b47cd8f9e1f3422c496b91322af459a4963952a29fc53b496197ce083c608820c917f22fc6bd885a92b307140e4816692970a9c03d82ac92872fac73e85df127b) (ReplayFast.packedGroup 6 0x1a025b6c5a9104d2a6e12f8850920313e40b584f59f5e13d47d8482b9e963d047a9882a8cc72a6c33144879f5e3ec427c8901090d1fd63c087f489df1b242774b19936a1d2a58bc34f12b62db2179ce9305e63a52578c9e7152229da3d2c17502d91e1e4e589628edf2dd415f470b962e2c645fc46e791b61fd2326d02720561dba324c6e707a11796022841288f727c454889ec852b1abc5c585bc850f1e1c23d870a83bf1e1c3268af10f4a0a1c2f281df052a19247e4425d8f0e11ec12e482988f620a2416c47b0f0e20b2427caf10c9a213a2f9c47b0be5161e3c38af10c9a1e942c346cf8f0e1b3a2c1c64d15e2160a386c7870e190f963c383e4835b19340d642718f0e193457887a504e11af63268af10d79107e3268af1083d0a163c38af10c9a1e9414246b18c9a1ac22c2c64d15e21612443c64d15e2221a137c64d15e209ba12dc64d04b504be326812e88732bc421c427d95e2193413e46f995e21be2005caf10016399473d46d58f0e2bc432687a50da90e2e23d838a87a311ec1e84b938f0e3dfa5c8caf11cc52e0e5788e6091b31e1c7c040a38146022446c40eb882e07b4075848c96f321e457f4b778f7a29b25bac53d081d2dce0c0867696e3064433b47798f7a2532110c52f0ef107e657887870c9a07e436789790441209e23d86e9104d2dbe21b8e7c96db2f9c0c2896101660ab25b5c6af01321c5a5b4ce9f1cd21aea5b2cb49112a2cda394cbed13f61ca25b1ca95139629ba5b0caf10c9a1ac421c882104dd0bae1758bf696bf2a244ae46c18d82089a5aecbe700822d325adc5b509552d5655c863296a318ac59b4b4f97da2e344ee4b4d97ce060459dc629040d2cc60c18a30815b02b43a54b298cba33244204b2592ee235c3b14b158aaa08a2588cbeb03421d2a587c6290819278e5f689fb13c52c160c58a3092f325e47a5447b88f642145dc908688f711ec5f54b039d1a1732128cbed1572199202fc25100be06a2580cbed0d5e1ab4666865c95fb2fb4332866907950bce17982ef02d52be60e18be895ef060439b4af19cae09b472c486197d639fc74588608b8b171461f85c095d7068c3a54ae1891a183a56fc6c304512b6e049860e95af00fc229891c95a724648174ad1938e27340b44931808a103a0e6c53b1261071e0e681c6959f0d545604acd8d96162224cc16b007a1262022c62f008a2f9a042c0af08e202121a1c3430fc12b2e05380bd0e952b261d58416958f068c0a64ac58da21b5a560c48d02d6025c1574a9389be309c270493d9cd210dc738893c908b14ec54948439b7a36ec422884317f124ce0b489330d0905de0c18176956f19345f28da510a6096a166c48d0599216e42d864d8c9a2f9250fce731d0e287a55ac09d057d06be0d7868c956722147ab4ab185320ba44254aab8f3a28ea552c7cb0a962912551c3b30aaa1122550c1d509292a7e44c866e953b2c1465b8b0695270eac3cf4a8f899e0afc4c48045069e081a231cf5f08c63d82543c2271d3a3ac2542c46d02cd29e6059816a94eb022c1614a7389ae31d426c433986760ce252fca5f0cc129a60f7898e94cb097c4374a61830216f22d5c49f00fa129a0cfc19f0b55089e3d282268b131e942c445cf8f4a173a380c7a50e0107de3d281f683f31e940fc42218f4a088252fccaf0cbd29565bf87f892c71ec44b14a538d5e197a528c6c50152136a527c46d07630ec433d437d8a7a272c1be853b17c5293655c8a4b96b22cfa050c0a1013e083204ac4a709460e9404a406f80da01bc1614a498342178215cc2b90566183a523c99f03e91b1e3638664948b149c235852294870cec24a47a386e605cc320470b9e7e3d6452087051f021c2c7c9870f1f4e26847de871d13ae1e8c2f94a419eb220ea51fc46b08e6084a1adcbed13f60d6a51ec18b06761eac04882a694732fb45038660946f1ebc4ab894c946b2acc4354a33831217a42e147c19d4217342ef87c094631aac1534a2390a230ac19448cd9c8223347214a1f886e3a7250ecaff198a2c023b7d03b207a122480a86d888af40dc81c8b1d0edd04b67af8f61025a115a4aec95112ba2fe250dc00502d9285e03c899494270b4c15649bf816217124dac2d705a22fda485c9d31215269e47388e902d1266e4a585f102d5249e43c866e921b2374409490b8f8a0122461c10301fe10522fec6470bfa2cf2420c4730cc120fe357866486c72fa41b081d506c51d963a582d3091d03d65f180f519261d923dfcbed155e02da3d2cebf069e3af20f2c1e51c5e38da3c3cf7708e63dd23b7d03711ca40e23b0c6af1716128a3abc83f108205b237ac6af0cc9160604c834b054e3144152457f8096083a2bccbed155220f2123c24704862fda2a0c16b091a025c28ac0791316265c067450f967e32ac59a40638a4e0eac0f6405180a2018c11a44cb9f2640fc7d3902f1f7a275c48c43fd9c361acc5f38e4b1c9a1f4c716869c865b038c1a083fd0659130e5da8662892b097c3b7449392ee1ebc32c43ad92ee1ebc3b0424d836a25dc116c7af1299009612689d1004905464c78fb91f7617747cd86d0808f0cf424d832a804b0094477826d208e181c305835306560cf45f187b117c900965f2824d004a26d41e18047019a411c30386090c06182c2bb88ef04da0544195833d17c6076421f822d00b6)))) (q (q (ReplayFast.packedGroup 6 0x8b64ad822c93c32fb447789e098fb2b444b14c7b83aa1bdc3094c79849e05aa63bc05508852f664c78bd91f7124865f689f5124131ce5a28b4098e30b6c4254c6d952a2b4407d444b82d60a6402a844a95ff075430947cd83d618fc3e68b2b15fe068c0fa42ed85e20bb40b54c6b8fc631a64108c1481b3016c49440d181a203642224515812614524c9c9cb1325318e072848c8afb14f42be8875093131864cf865298bf02bc4884c5d81a2036408042238c3e088a3f1c6b30fc62ca2628c2fd11a921d61698c508eef21d43bb4c5b98aa123a62cca8908b9315602a8453125131460c484809897152c2914c498cba333432d4c479d3a173a5dcc88517710b9e17381b887ab0f545f54c4397da23bc5d78250987b3db4386413b82762f9261dcacd0bbe119230ccbe70c3230765f3833b183930e64fd8bec87db0fb433d4c1d831608325e4c3e1179126ce5d789b28ccf3d2c2f58c1c829b23bc3334143960e05340a1816c8e4b18640c586ab0b8d09e6392883c845f09e41174a9992ae1de243bc35110ed04ee54c813a985f1b04617822698633ee414447f786c21fda5e5c86305110cb60e5832c850724247ab422187ce0882135c26b05052efe097869c97733d5c59dcf6d17051cae7d486d30e552af646b8a369563407481590410dba0e3413c822f17c215941c7903a82a31b4c0a84a3d97222f2a49bce691ce21ae459d48d99f523ef21e8d03b07a11196734841f159a2dbc443445f936a119422f42f595620b9c42542eb9d263a5417a82ea812b14ec04a474d802a003451e43ad92b60eb238cc119024e24da380cabd11be1d322b8c57104ce1c6213fc70104fd07de0fb827e8e071c04381438b83ee1c0a13cc38b04f109ae1c5826a8e1b23643864b9191b23e525c1c8d91f25087610e8b9083cb07945c845cf9d6e173a594ce4d17052a965dc86c917d5293e1ee8aa48ecb1d945f54a1f98622fb23a1c74317c528164fd878694032ca45f648eb95222f92249c49317c903de08a80f689c713ac362846b0a9602a41e084e2816f02dc5f64757824e281239dc25f14011b9e3bf86e687370e6c52745fd8c5617f223ac56f08e910164758aad10f2101230dc46d0e7508664cf82188a4b186c29246cb943e14922c4c6cb0b111cae7de8fb9177d05866de8dbb0eae0582385c70b207106ee5f381bb0e55290e0de8a42910f221c2c44c01812e033a1a8c351206d2a764e58b348597235c4a64077858601dc1654a659d3a1b0230dc61b143d117e22f848c89971c747b685f311b2132a2c1c0050919089e2c1822694772a4453848779f7a30023fbc33b14c911a62348a3a82772f943ce8bb70fee196409d8753153a2c2443b89b10a0530de06b844692ff2a344bf47a18e3a1e8261ac4390d711b2e35e84370d9530c65c3865e95e329fc3d88af0977b1b741e84b93862a0c7c16141b183620a220f3c1e717050ff61fe8b8296bb3dac5c941c597ce0d040e28b5c8c3730bc74e43d1871a15941c5861b04f20f441174af783762bda3afd015177905963af816502d930be2ef8e7e8abf40dc81c83f70bf617e42af4757800a1d5a616c1a3160d195632a87ca985700fc5874c2988422f025e4c03708250b964c783d7205e20a4391901b202a12245e442e19d263a5417282e1053130961eb902e984701143404c219e6e3d2c2f586ce91cb2c744724c1f97d238bc3e9841e9813386c5f38be91c5e1f4c6044c1d9ea6303a143d071050d2cee29284371d39083e5f38041167500ee01d820e91172f9c314888a98373ad42e7474581e607fc3a24c19812e1892288c1b50a222cf260ace4b1705106e20d840e8e8b03c43e5885d0e89304e0e2819e9823113445342cf81520b3a607cf6917253036049829898172fb45d783850a39106e20d840c88bf117c4da4c098d3a10e2603c07701022442602cf8f1f45236e46d8816980711341ec435186a240e2600c9d717792ffe1548c3905552ff621c8e7297f702a41634bf587862bfa5f9c4390d752fc62358bef864213725aacb5517d92f8630d83d097bf3d047a94bdd8d762b325edc98f1e7e3ee47a98bd99f462f5e7b48b931f1d20ae4158b9297ab0f2c5be4bd397ce0cec0de896096d30ecc22684468fcb0bcc00287e48a4b39cc292488d97ce0cec4464563800a158a445c88b17cd250e01b82068a4b39f44a18e8716d1137627084dd076614925e8ceb1044d2f3e0b5829907b12f3601f845308252f2e7d387150db626844eb871d123240bc5e4d03f0dba209a5e3cbed15722ebc504851c978b2fb44d3835a97872fb421987f91702197a33dc3b90cf51f7e3ef8b929783105c60884148b0b16142c44bbf84e60a245dec71d12321e863d085f286a317e42fd816a86930d241a848639f223e8c1fc8fb88e9b218c43a8a9e880310043a6490d971e24325ddc035005d1f3659787cd14d92ed636886cf8d9a1b3a5d5c0e306a626045f24ba78a5e103a4eecbed171e27725d0c2b70d19040e08180ff081d2e7e5048048973707cc28e4b9993962d025cbc771091d2e565d1865e9247097c4918bea9627060c33b49ab93ce247a3a1c74310661a3a3f4c9ab0fd10eb647783ac90db041c20741e986b20cdc198413f97ce2c4c4368a9d027e07a23a4caa70e910cae13688ef06760caa3efcf4b1e6e17ac3ef4b7594fe) (q (ReplayFast.packedGroup 6 0x1a2266ec097055115fe398816b0afe0c5a460c6a30a02230266dc2ed0d460aaa66ccbe903aa18fc1b08a1d88b608ec02a8a1c99af2ae46624cd58476014c0fa4cd38f8e328654a80fa9673328459c4c45988a08d25b2c09709d6128a25fc26d11de238c25f8bea877f2d240208be6872f0efc1cb49e1955e2d92166c2cd17d521665f68a0713c2332442c4cd188e627ec50a414d97da2ebc0a6423f82ce21f402d823e9593185c5644ccf87760e5a665c29905ea025c5ff4cc79f521c544d0871d0dca08bc32486dd207e40bc48c89d707f23ef2662cb591396143a1aac25f06760d52661c5590202305c22349e993d212a265fc25f039e060c39b4c2b88a630aa40bc8f3102d32f629e841699772fb446e8baf06051a9629c86a50756129a649c88f192517762ee8f8686cf05ac1d38366996f09f45e84cb595a20302659c195047611f6059874a88cf019c23e446185a60b5422f846108ce05aa658c091122527b64fd89ec922b14f41908913094e025c48a4cad889a0ecc6568a95020132b6537853d114d203e27383b3101d32ae452889911360dca654c2fd02d20dcc34c4c7d80f631f204ac7390129329e24f840f013a308a652c5ab09a92ef65f481c10c7e17a2326d027203a40ac32690411779328e63784409943332c59b4c9f873e32661b5867a85cb2e0c7d38fbd0e1e275c1458f8f1f463ee417241af93ce06ba642c16706d6320643e89c89227244c2504c7d8102244c51d4c6b8de22fa47178e3718d51f0673888611d1a1f0263ccbe30f1629fc15f4a3b810201ec25045258f6228ea13ec85b0de238dc60a8e7304fa149411348278dba209a62ecb49166d08ae5f58977045530be20f8c2e90ef0904122890110ed221e73f88868e171c2c81b4c5b811a23425fdc62319092f765f683730cb51cae5c187110e5519d604886748fcf39047218be90fce31e245dcbed11de22ea5b7c527116928e647786608a0f128423984a1093a26142838a6c93ef11cc235868c90af2fb450385128f0f2fb45d68a388d1f07c45a0460b84da215a2f4c24500aa116a2a8c6e30dde2fda296ce6917d639fc21b8bdc844f216c3788e37182a1a7421c89371cd2107c1138b6f0d810d2650c816085971f1c165408987be2fb404489fb191502260448be481a306242f485be8113225404487c717da27ec31f80d117c6323448f864b0fe62fac1b0825f13a22bfc55c89d3052f0e243ae40d181a2185c62e85b9052e114c227844d17d6097c1b08348852f2fb455c863281132f9444a854b17da1e1c47b88f504da316c55f863317d632040688c9917c6256c641863f06c21dc404486c917522e8c2a88aff0a5a1a3c41a883717f5022664f8bed0f0e23dc47a8c8117c631f462d860b0c0e2afc64f865f0d5e18cc5f583610a961e1c13685770aea18fc4ee8aff0d6e1b0c3e58089092a0cfc19b8297109627dc650892886db1a841b64ca180b6188a648c7a71921327e4fd8bec8f0f316c55f8c8117da14742a5863317d61b245f183610c7e097c57f89fb0f0d316e31f861718f52fee3d384ad16b22d0257fc77113ba316a296cbeb0c5e26f4209852d05322bfc5fd4c9d96a610ca1afcbeb03420d7a64dca8907a53206640873b17d5145643a8514992f062464b85ba91a3062c4684c998f8e2f92368cc210da126fe4df85bc992f02ec053823e992b0bf44934c93958619ba2f0c3b50bc130362dc82f50902183c0c48c0c99232d4c5a042cb92ee0b2a647c44d12512c963e38b24991b25dc477822c99130e2432d447f88fe0fb24eec44d13b931fe1f2870e98db11342464c5d8c2a11442dc42f5889a114c17a4aff88a2117a50ec19502d51e661ac879885eb0bb417a49dd876611222c1c5830e951f3604e83828b3b068c50e457d8f3a2faa068c3df01a22f920fecbed11c60d6a068c1fd17d6034455f8bed0f9a27ec3e389dd04be16742d083a70112192c1098be3067a15f2044cbeb06c2097c3b8863f18aa0224247816b08a2113c36186b7138a252a3e6c1fd17d603440638bed0c7e15dc2ce85a10f9a2f8c4fd8c8b074e07541b086f704be1f2c19a8771066e0cfc3c3808918aa123c36186b71095022631f8c55125212340b5805b0552022431147cd83fa1cec5f5474993ce1d22201c6c3162907f60688abf0c6503465f28c890f8e2fb44fd8c7f0c7e03445f1895b13da192c62e8c55091a07f402d8177074222540b384ff02e202bc20188f51355100e4a6897715721d7416341fd8c7e2fb464489fb01a22f8c3258c5518fe27b462e8a7f0f8e247c3f98929087e07f420183c306c21f3447a88f713551f3631f889512b61f1c0ea8aff129a0c7c4bb8c6d0f99322e5f688e3171e3122636c771154a123a068cc890f8e2fb463f863f191609b447188f511ee31b462a80d100b605dc1d383a102ce1234046833d0c1d034631f8bed191623d464487c711ee31b462a88ef11c609b463f80d1125211442278361069312343b8816b091e024c36186b70692183a645cc8917da27ec63f8c490d5e2e3c1d3833d1916097c63f4c8b8f8e18fc43a851518aa15f41094515891a14540b54c878d8a321a15dc2b505760ab2644c63f18ce31ea0bbc26102ed193e3288ca30c9d321e1e08a48990b059c27f817699032fb455c863284f32fb45c5827898ff2fb45f58ab90c65) (ReplayFast.packedGroup 6 0x15f43294137957204c44e6857b13d60f7c29e89b9151a2d645a0862b026e32524f5cab916b22cd22bdc117026204542bd89b9151a0f74099853d139a32bc59689eb08aa2b22657c53d149a2d6431589eb08aa0eac20b4c9988d62d9264ac9eb036611546714c8782320454412cab916b220923ddc26d0cc104de3aa8be4826327343dd8131026e321a649cbad115632bc3304c8797c626e45468ab916b22cd45a089eb07be115431583ab0b7132067c78cc698a3263c1fc8fb8980302a46004c4f891e02843b246eb84be21d2084cd910212363a1bac3b3088e03a454984df17d602d44bb83748a6f280c29b42298dd608a2617c3e700c530a63bf8168854301141504bd58eba15361b98bec845315341144bc386961ee25bdc6af17b92dde02681668f1b2fb41bf85128efb1df43c68656962f1aac66e4a33803e00642398321122103465198c6701a1172e21b85cb17d524c61ef893095e3129c487853d0a4e2ddc5f1421d843a39040f288891c3638646278e42842f011410b457f8afe2f9a2cdc3db0b3528e65f684e115262a9451c8bea943b28745f449f1985e089a344c9f115e10936477824c84fb0494344426f84de09f2008c01119012b7e08b8c94957b255c58b4ab184de32da00bc017193129d60938c50858b256c1624a6391ea324a2f4c5e917d127963218c8684470f7c111464d956219324cdc9771579236e5bd8bec91a70f6c66748179422205a0bbc57702ed193e3278be480670fcc0194719941e1c6245bc5270e7922be04b8912915727945f648a1803a00643f348838046007c3f34781874a139c50a47339422051a1e2ca9716ae0f12395c62b16711b56315873e8d930b6c0d446938d5e2e3404c88d28c5f1b0c35b82468a930c84549409b8b5a2f52016c0cb005a026a02bc44900ae10fa0c8c1a717ce18a41d581910d561524533850d13aa018c5e0844d17da2abc314818b0b8e17ce0c5833b1246266a2d1cbed175e15b22a4c1a717ce0c1e0c5854885c300fc2e6419185c22fb45f181a717ce146c53385170a1a05c447485a317d633cc07989590f5a1f2c31483ab030230ac26681910cb90b865f681a717ce146c533850d13aa274c4e889e7134e07cc0b9865b060e01ac39e82e102cd168e533877f11b62f922cdc39f185203822a4c62906c914b63998be687db0fb45f645218c2e07b222fcadf03510fb61c28386875f2aa44f2428994722fb20d3c28914ce1e040ab8be50a36069c3e5817317da205c4f342e187420fb2144cbeb02ae0a241d087cb197e2fa2144c51b17d232fc1f687ca84f7062415641918d9219dc5d6819117dd069e1dc854882af03cc07884b30a5a038c5f28a5d0f020d4c6d280f101e622fc5f689cb13a2298c53385210a1a27540ab80e317ca2f8c1a98989106a20dc07880f3157e148428b850d175e2ea45d68ba317d61e9c3648623077a2cf40d583af17d209b41b0849106622bfc1a78c170d022da431785cd091d055e3118be30e561abc8138d8f0de2214c0d681e500162afc4e585eb1e963cdc4e889d313aa411c13d862b16922d1480a866104da28244d3838917d639fc7348ea9086e39d437e8e8b07163a8438481570c5e122a0abc681069e069c45788b71c86386460a884f02ae002434981eb17d20cc443e80c7082e07b4226845108be0ab40c4854084f7411c5f18989106220cc1fb90270de2079400588531b1e2afc2f58f4b1e6e2cf41de81f103563aa440b8be91c5e31ac5f58e7f16c20d8473b886104f61b2c19886fb0e06306c5e8834f0e12221479f86811482199c455862f11421c345c88e191c8616246108f911f521c543b490710cc20b844d38e690daa3efc2cd901504e61c742f9903f205e24641448fb909f21dc414c459b8b46166c4de472b957e197a2e6c4530ed10ebe5f58be501c62f8c07981f1075e2fa405a836111061f2c3d68a748a5b22fc37881e50016038c5f18a5d0f020d4c4c48be510a636946c780f101e62fb455f89cb0bd63d2c79b8a670a42145c4ea864716562c7c82384b3204e2d5c5a98cf917d238bc635901516c239dc73986fb1d1a1734381870902ae2ebc5f583610d92248c57f4157a0e22f8c4c4883310620fdc4e58f3713a2274c330865f1412269c1c489371d52173c2968bd1110a30844158f3f1f2229043868157170e3e1c1fc872a82af41c43fc8bc302ae3e1c6754cf9906a20dc5ab8b5314aa33bc1e5884c94ab2e1452a4cf78c8e2cf267ac43f03ea032404587ca99e70ee42a44cf18192111a644c299088d29e66448bec93d308ec66a8a788f0327a43e5817301c62f8c04e851b0a1a33b43c089e6888f111c60b844893d3146c2868cf31396146c67a851714ce146c5f480e317c61e0455f89230192031c000809d0a1a27544e981f1181633c45f5836108a6113467b86ab13d133de3b8816a99e333c420b4cf587420fb2679c09d19d933c62fe8448989331245f64cef92da19a2676c3ab08dd33ae7d8872a96db40ec8388b6c865b1bdc1964ce98c461e3a3cac09104c60a9a162c34f153501ce03d807305891c962b5816b09560ea4392444b8ee2152c25c84e709d6112a27fc4ff055519465f2850302da1e543284ce791c62e343324ce597ce256c4de866a99c701142084ce187561cba66fc39f093d21ce02a83168dbf1b7c341468990e6))) (q (q (ReplayFast.packedGroup 6 0x140a115cb050d56062c04e869b04560eac183893f11de171c5a4886517d614f4075422b860e2b74128419d8e620c5a0c8cbe90282005c55c88e3107e01bc315831d15ae06440ce831306462fa4321857312ae238c3e487cb045601c40358321122508ae0b387f10e7a2fac29e824f130d06760c0819c832327fc420416597d20914439414182820e8c236867a82830c745f480d500de20dc41a832306122a943158bad17522e8c3d3873f031621fc1038321004e059c038806d1221035657b874680df01bc06a814117d2038c193878f03222ce20a1c6ab0316025c51d82b0828305045f488951292251c06a806f106220cc00b8323063a0c4c184822b0f962bdc0c08b730572063c5f581a3175e2ae40b28143107e0014323857f09d6095e1d585ae84570e8c23f414197d2226444a89491136251c06a806f06460c240c5896106120c745828097013a1cc4002850302820c743e48257045505062a5846b0e720ecc54984df09c202d4552814084af0dfc3c48af70ca9035e0c586ab07562f4c1608bc081ab01bc00b832706460c741848ab9075618a406b889b1292250444a88991a1a2fa439f8b7b04ae226c44c837315722dec5f483ab0c522f341e28837106a1f24127853d1506105c39e809b05322d4c2d58b3f00e225c406a8beb15ee0c842b0816684af2c140c58c1d013a0b0465e886481af0c2419387c900de0c741e28ab9106e20d406b822317d1035e59c861112de2cf44e883890c8e035c4ab85ad028a2bf206bc3ab0c522f3458286ab031601ac04b85c70be20a640b5839b179232f406b8167198e241a127c89b11320dcc1ca868d0ffe051c4b841459506295c04d40d5902e1b9c04e8b0480df0c9c1918be700de23dc47a89e709b101be00b8be7112a0c9c191831d06260c246d2806f0fba1f6c02287411a1603545b7845881ab3cdc70c888903ca2f9c4ad87c9112a25346d2812f0fc639dc1d688611cfe1b2c2e7888500161bec38188090ffa2fa41d58beb106620c41fb8b63072a11cc50883730cf607cc0b987770a0600141d882870cda298c0d1823b0e96095c246406f9c3222240f2800b17ce256c3e48895129a369409787e31cee1bec79b83ad10c21c0c40488030ffa25ec5f48e7f17d620cc41883f7106e20d400b832706460c741898309028a14143358503031a001439b80d5036601bc1d5846d0cf501be24d8d0b0d96173c442806f17d20eac191831d06261f24184807108e6059c538813700b6009c54187d9116a105432b8abb15722c043238b5301360b0418b406f850e1fc432181a1108e059c66a88cf049e05c40378ac103e616b436344d9912a2ae46798b410c2e191c309445983222ce21d8cbeb0c8606844f28c5516b50a1e7e2818d1e6e3e1c81383b1140e0dcc7cd886710d20fe47349015113a10dc35d90470d820a1a1d8c18d075629c409b893916021f644e8849f0cae01ac0b4816710ce009c156841508a612321cec77f11790b7622c8926857306745f442b58fe62bfa14ac39d076105f601f893a82072fb455c88aa81ab03cc0ff8cff0f95005e5f6801717c60c8c18e83130f920c2453f89fb02062f9c0c58be509b21fcc16e80f301e2143428d829511de24fc4718beb05c233fc4328167013a2dcc0be860f05720ad406a848e852b2fb44fd810306460c74189830917ce062c14a42dd8f92005c5f689fb17c6040c5f3818b06460c741898309123e0b7414acbe70c5221fc5f68b5518922ae45f582950eba0e9c627410382062f9229bc3b919850b7647b88f513cd040e5f480170f920c9c5f681030a362f8c1d682dd17d513665f18a7f152211ec0c88a7685bb32fc67f87ca82072f8c4ad8bed13f629fc48f8395152e2a2444a89d313a20e245f4894d0afa25cc29b8ab91892270c5c38b8107961e9c3084017802e27ec5f640c592e6080200bcc8b17da005c071862917ce2254310862718ce185c5f28b710c560c9c18e831306122ae45aa8cf30bfa25bc5f58be913a2100c62a83890eba124457f848f0a8a11344da88c30c1d005e00b8bed13f60c2418e80df01b62d546458beb018a0c8c18e81830e6e2fa2062c167018a040c2dc860f08a631b200bc323063a037c06d82dd0306059c1d0801685bb2d545f58cff09361cdc5f4408197d60a6405482c905ba020442584030aaa108426c4b719396334a0bec17d16e134365f48223112a2f9a0d9c9d30365342e7178be917c6363c4298b609a13191c5ac89288ce70eac6154095812a19ca683c6af07561c5a682c1a30336059c0b8876d02d20bf41ae4d038a1614f4346494397ce187c311818b128534065f48739047533fe1d0867a99fb2f9c19d852c99f72fb45548b4e99f3191411a401181be00d4008423b97d208ec60b823c99e7225459c4abb957607c467989d316712aee55d89d1167d33ce0f88459167933ae4c08f4b1e6e2aca3d2c11f0f4a1f9a4c3c8ef130d338e55c85fc978b283c508837303e225ba0d5c9d113a62f1208dc1ab112a2fa41b0833280cb046c0328768868b0d143414cdd8a561afa667c2fd0f0d331e0b98372996f07cc5f64caf87ce31ea64ac1a3153d2cb60b3862316e52a365218bea923709040c3821090932be432385e88ca721240b5457d8112088c5f341378a4e246a098ca07151a2734098813714ed15ee5f281eb06c2) (ReplayFast.packedGroup 6 0xd942cc80830b421a0c1b58c0d0b720414040436586120c7404c82a6841f2f9c0c5820e85671f8406a805f075a19142018bea8563068c4f740d597ce18a406a425d93960ec2036c07100da01ac489883f154a24420c0c5d30ba217542eb81f5005212cc038806d09b503561cd8be6815b005c6418abf06460c741848be7128630740c5807100d621fc15882a7016607f4050c3211225005e5f2801713aa1f245f683dd07be0f6c55c83c5014222543488be901aa005c1ef8bed1572275405088950a9e1a441ee83c50f9206044718763061a25cc5fc8a7b0159060618e832717da005c1ee87c913aa247c02483df01420eb45f5907106262ae4287864708060fe418487e1117e31ac37881e51cee218473f8f8700161bec7178be913c240541d88f4b1f36411c7e285eb1e6e39a44228307197e39c46c78e1906d63a1c34e807100da01ac6d2836506be33b430790270a660b44214825c81ab2f8c24d8845197e03ec4fd8beb151223bc409898717022572056ca8914dd02865f68017157227543e483dd00920c8c18e830917ce18a41c18b4d038a2dcc01f83ff07f62f8c050891f064202b40c0862911c613345f480d50cc902b658286ab19a2285404b869b03b205ac45d83b317d602b41598a7287072f9c3148bed002e2ae44ea87c907ba01241ed8323063a0c241b5849b00e201b40358be3123e0eac58288e317d21cfc1c1850712222a9441f43b1995627aa1cdc73f07071ce4190803f0ee9005e00b8be4809f185c0274365909e10e415dc983023e158c3f3429f8756105c564872a85272b9c672422b8c56185c59e41098312171a00bc01717d902b65898183057501be0ca80ac802f01bc5f180171089035e29d80410e5901be18e830900de04241158941112a2fa45f387b9160a027444f853d01ad08ae084806f020e0424355806f06460c743e483090f722c140c5809d012e0eac314822b157a0642083cbe7075a2fac4ad86ab064e0c7418987c906120eac3f0829307561aac18e83090a76041c2c686eb0ed211342a042938286027430782a7115212ec16a82d1031a0a64075862b0c4219ac02287690a662fdc67184028287256c4c4853d028508ae04e83ab0c520a6465e8a8e82871aac4c382a117d61da42268453091a09ec2a04109864e0c8c5f48143033a0424071822b112a1162115c0170212149c07183ab17d2255c03783230f920c245f38629179a1cfc0c8809d0d7d04261d5895700de1f24149822b112a25c45f3877f0c5204240c8422b86120c4c18e8323002e050c1938be9033a0a4c4e989cb078a2ae47a58e2f043a002c45f8c6b1cee1bec7e285eb1e6e255c471806f1f0e266c51b8611167a39fc43089730c8e1c0c38483e5028a093c7cd83f90e1e0a7c544839508e60dcc67f81730936369444f8d0b013a1b2c2e788851eae3db45c18fa71f7a275c1458c5513a6238c55c83c517d206743088a3712e605144ab899b17d60a7c544839506e611cc8388b3d0c8e100c82387e104562fa44cd89cb076108ae813822b15da2bd481c8a350ebd08ae41f822b1226007c01182b980be287214fc5ad15f9051653d81448527050c5f4895711c601bc193832306121f240ce83ab15722ce426c889b11322f9c5bd83730c522f34346873f02120c840c88287813a26120cec6170c7e184a0a1c62b12ae01bc19183130f920eac0848191013a1dfc07584530286067414c8c3f031a005c1d5895711c60c7418987c90642141c4e88b2313ce09341158a9f17d62a940d185b2849f281c292422b90820c84489419d8156027c11d4143875618ac5f4832306260c240a1873f02822d242e041438c561f240378957002e0eac075831d06120a640ce8b49155e2d3c5f3847302850676315836481d7105c29e80ea83230a843b741418176029c11d41098a7621b2075c413008a16e433f406f80de18ac0a08be716920d94037814117ce225418487c9063a18ac5a4819d045a03ac5f48809075a256c0c6801707562fac3558293197e0a7c084853d0e2d0426315831d06261f2408480f301c60a6c2938ca6821329bc5388a111646279c575866e81d7050470c888903ca002c5f383ad1cfe2fac037889506121f2418e80170c562d240ce822d086e1bf479b8da5025e38bc6358e7710c21c0c5f488090bd60eac80a883310620fdc4298f87062639a449e86ab06ca17142e78189110a0644383860f07ca03ac084853d0a4e0df45b08a6f1f8a3d2c35d8b271eae1b048238f6d1e7e0ec45c18667204e41c4640419d87560eb45f5889511c623dc47a86ab06ca17140c481910c1e0b5407582990a7a149c209804513ce29b45378373100a06ca0c8c09d0132025c26a82990a7a104c0228382828301bc3158323063a0c240a0822b17d2050400b8ab911c620fc037862b06460c4c3e483ab032206741d588e30a7a149c1278a37101219ec2398136833b105c226884101c216ac2cd8423033906463e4831d064620cc418806f0282255c00b8ab911c620fc5f4819107560a1c3158b7315ee29840d18beb125e2c844c342878c562b5c18987cb050e255c3e48987113622641b98288850f2fac14388e3113622641b98660850f28dc404828717d201c4035891306420654680428782ce05bc02d873d179218b429e8137053229bc239837318fa2c7c380874b158e)) (q (ReplayFast.packedGroup 6 0xc7418983090a3e146c28b806d13ce12145f4864719ea01545f58aff13ba309c0b5848d0c1e26a403e816701922a4a013c06117da23dc47a80170f92279c03386090c4605bc0138373030229b2033c06117da23dc47a89e71b4a2f9445f88ef17d6238c83881571292005c55f8323063a0c4c3e4830900da121459c86470c5608342ac80cb005600a418b81f5088632b42338067091a025c30740cb9cd21be473f8beb086e1bf437881e51cea3a2c75089e7157e31ac49e85cf04fe2ce431584850c8e01b47a590471f8a3e6c3e484b3204e032c0458cd50e9607d448082d5091a0d440968709019a107407489e11e6e40541d388851eae3db43868a3d0cce3cfc36086bb1a1614ec20680ff166103a621b8e690de2079473a8e8b1d4231ac49e85cf1c5e2fa47a58fc517ce386c60487d30d761b044848f5710761c3407489ab041e2f8a074cf870f722f8c6c7885301dd033659c862b1959032e2ac816701960334064805702022a4c074816b091a01f4307420d91ee23d44f388ef17d6238c46380fb14de11cc29e86ab0ee62d942a08a1d02ca335402e8be701160dac24541818a7a22d20abc313063a01845f688ef0ee22fa2041c189142501b65ac8a9c80c30c8c1848083112a2f9c5f480610c521cfa030c08317d222545f383230c5201841228c1c80c301b400b808300c22f940718be31136226455f8157140a2fb20abcb7b02870eac2d8406180da020c44a889b1132005c5f68abf0a96050c5f48be701e2005c1918313061209143ba823b00c2022c3e580cb19e1050e0a18beb06e622ea0a1cabf17aa041e2a58bf081df39a411384370b0a20ec41582e4818f0f7464440ad954a1bd2041c06d01e6005c0788bed17ca038c5f18623157e0c8c18e83130612147c28680ad17da145c28d850d0a3e2afc3e481730106022c063808b02e6020428b851b0a3e2afc1d6815717d61d2c2878be90476191c0598c5503ea27740b5899f180e1a5c5ea40c797ce031c53388bb0cc22584314874b154a02cc60383ab11fd031e5f38bed01022afc2428b3917d2191c315873f0a5a07d44cf825506e622ec330874b154a2bd460383750afd02b63e580c7019203bc0838023003e2afc1d6815717d6143c5f481950159041e0838be714ce0b845e088bb0cc218a42268aa5189d041e59c86d517d103be55f8bed0a1a146c28b80ef0102147c0838c2b0641041e5f381570a1e191c02b832081df2fb46688a38815b191c4f4874a80db01b45f24081939627aa036cbed002e2afc191831d06261f2418486ab06ca2f8c03689d5139627444e982910102114c0568abf0bfe18a43158be7077a191c62a8be8815b21fc4ad8be900aa315420586470c060ef45a48b4b168a0eac229801901d6104c2dd883108660174472847e81031f24189831d0646005c3558be305222afc1938309010217fc2c585970c52189c310862b17ce0ef41d6864717d22fac3b88403015a2fac01083b313ba2f3c2a28458815b05ac246848f12961d2c1588bd481031f24189831d0646005c3558be305222afc193830908522f9c106808112ae2af4156894b05820eac0b583b301de2fa422385550a8a1f841234081957e1aac5f483ab072a261c44c85a280db3cdc1b28be310a6363c35588bf0de207940058fc51f36005c55f832706460c7418987c90612247c7c383f9015a0eb444a822d17d639fc5f48e2f18d610dc3b88e770dfa2184381806d112a2f8c116897317d20eb45f587c907560f1400b8abf064e0c8c1898309010213ac27382b319b20e6c50e408197c6247c3558507013a0e0c29e8a7b150633441868c91013501b6734893d0b9e22140408599010616940c590151c321a74036898b09ce0c843f3907108721aec3608f3f14823d645c187051f4e0f9438a89a1020e1824823825d1b4a1052083c7c9075607b429e8a6f1012041a036c89517c608b43e4891f0756141c036809d070614f4668874f14d6059c40483e1028502065f183ad17d21dc444a822d12e62fac4ad891f0fc20eac3558abf055a0a9c4a5879505ae02741c1853d14f62a0c04083ab157e139c190818117d2191c5ac8c5513d2022c1b541818a1e08ac30481ec81032854668884114d61d741e5880901020ec434840ad86ca2f8c3e4891f07560fe47c38f370d5622fc37881e500163f147cd8017157e0c9c191831306122f9c1fe80ad031618a473b904704ba258443f86fb1e962fa46048739048217ac739850703022c0c04e8097204e1c0c398829920e21c241d983d907ca164c3879015134221dc7d38b831eda3d5c44285cf126e1b2c4ab8e7f10ca2ebc420891488ff30b411d4459895e12c44da82c888532f8c1d6895b17d20eac1cac77117c610a453f853d0e2e0e5420b44298ee22fac214847313f60c84489809d012e1a0414c85e488531d745388b970ab20ecc2268446872b025c14c4291957e06342cc85a1031606245f383ad112a256c1168beb17d20a440f684530a7a03ac209880900ba0e5411d8c9506e50a46214818d08e627ec1b98a9f0642068c148891288531d745cb83b3089a105c661853d07290a46148874a882b161441640cb819600ac0b343b18542207a1cdc6470a1d0e0e537880913110d9600b86ab157e21140fe851d0a76005c06d8abf108a18cc5f586eb154a0c9c18e83130612) (ReplayFast.packedGroup 6 0x91412081068bb7176c630476f802e0cd23b5c71510c1170e73e8bf2885b2fdc4da842c8b7f170c63385be8df32fac73f84371d0e311a097c12f165238bc5df45e58de22ff42f28e188ac31be42b046bf8e0e1c5437d88610d7d06b635481ac8ebf3dbc5c147559ede2e42386cf6f0e191d1e7b68b90895f2424257473f92123d6239bc885095d1cc64428f588b9f3a7c2e7472b9d3e2f4210ec21d1ce91c9e10e8e768017087400541e583ca39d238ac1e51ced1c1e0f2800a8d73213c35c46bb909e1aea378c84f1ce51ace42d86b284df216c378412f825e1aca086c105021901f6137807c8b37166c5f6419f92b2067a00ac015193d1c166678bec833b0f7c0ce46f584de27c22cbc3f10b2d1bae4fd890c875f0ebc5f64507803e141a286c7c30a19116622c8bec86eb281c1ba46e799ce2fb21c0cb8b07010f865c78d0680230f84008427d825209f236fc8f115bd19be3378bec8bff04642ff46d594be2fb22d9ca030b65133e2678be2823b0ecc08e46cd96962a0c67742618f2e23b4393425584c20952365cabf0f750536554814c8d8f2aa465d46c187ba07ea2b0c6fb0ac11afe60d81f68ac315840fb40f7939e03da35ecda5025e31aa354c12f0de103de3aa80f68d232fac73f843708711a060e784948ccf1a443338be51b4a04bc3f1888903ca39dc340870310c21f047348b031ce62c94604469d91ae0494447886715bd1a5e1d385b88d23199c44481e51d520e2c34087e3025e3692345c3b910311a1e0f28681801639dc37d467b8c52246a337cab91175199e3378e1b0cce1bc40f2800b18d639dc37d87030f8221847348b2517c919be33386f103ca002c754838b0df631ac73b40e188da0382333c12f1b49198e47a89aa8caf1abc46d465593ce2d02325caa905650946552825080cb00f4032441f883e30ec44345bd968a1842240c0bd09010bbe15282ef0d15071e0e38b2c81cf039c2de461388d61e02301c02100320cf4246809304be183a2ffc12906fe29d22f2c7d317d1176616a84eb1801175e04c8a308bab303c5ae89790d99174e56688a1119a1f922e8c53b19c1171e29d8cde8b83059c01b8c848b6723cc3fa4529976e2aaa0c9cb0d032511be048846e869b1aa41a685290dbd16861ef81d503390c26323863f061107f65f681fd199a278a2cec2fd17d9067e3d6819f02cd03e637b80f88b372ec42ccc3850cc1165e37b880c899f200426744d992a605c426c42d992560b645f5458b8a7a149c5b1457f988a07d22becf4b0bd61c22102c9cb149507860f082048ae70dcc1c341fb8a9607ea2b3cab912450fbe1dc83ef087d158e4b3895b1cd23aa42b0c7c11835152637b8c390c950ac65f481bd056114962a58afe8a3f2a544404513975e237455c88070acd1436508877c859b0c845f58bef154a0b32283c01900421502282c321115e05aa037c06f17d513861588be8859b2fac26e8a93184e0f0c1d9859d0599137e5f48cb317d5136e1ef8c5489b3254c4af8bf88057276c5264029805600a2266c9b7126512ee5f387410d0d12c6314889517cd12be382870712f23d5a249c85b0d3909960d08264890b38dc60a447f8352243a233c9d301ed1166554878687d71aac43a41cd87d607321eccb8d15520aca172c02100460f6208ec023003a0b92032c11d0bb20192225cb7517c50f365f18503079910a65ac8b98866309b4477833086db14ec214410d821a26d41b6404f87be013a21cce8b1d4110ce4ea8ad6805300a421f442997162daa20ec473140110563b68c8c881723343d243fd88d615221ecc54b018d0ec64e98bdc874b39a421b85848737255c12683958efe205a033ce2f17d22f9c70d8066870723bc33243818d5e026424f4375815228ca1b2cbe90c7e006400e805519b2119c494432793f62662191c0b50152124c5f5431d96920e02189cad717dd0c265a483bc85cb0c841d28c0285c31e045cb42d78c8e18fc1de40c5929e0312070c3b901c10ace552866485630654120823a825b14ec1ed812c854f324c5f6406b9e9624247ab870510760f945c18fa70e2a268438e8fbd13ae2464817903f0dba0e341358be10aca40ec815901b131e3ee40358fa284cb09945f4429192b622543bc42658c8607d212ac19b0ed5092612488c917cd091e4cf81a30f9d08b662a891484572afc2ff8b50844f008c00f8be7030a1cc45e9420d97a609145f341818c562d24104417190be18420abc0b3047504b631583bf081d04065a3895f15062e1433440ff9e9604b438440ef97da23d43c340e997da23dc42b40cd97ca20dc545865881972cd432381f480d73cfc03540c994de3304536407d8d7a10dc360407184ca2f92036cbb312f62d5c331406b8cce3e3a00bc01717d9009e22684530a81005e01387c9002e036c03880f100d62f8c5f28a07152211ec538853d19d9019e3e9822680c340dc22b85911295005e00b806101e6188c5f280e317c6009c55f831d0626147c28d8a070f0e22ec081894911ea23dc357868913ce12141d58be90c8e112c578406197ca009c50387c91522231c0138a070a25009e030893f0f92009c06d807101e201ac5f28bed11c623d45f181711356279c67686ab0e9a14f45f3868d14de0dcc07b8741100a19fa013c017004e03cc311806117da23bc47188f711ea055c4a48abf0646))))) (q (q (q (ReplayFast.packedGroup 6 0x2f7433786af17d6002c471829117ce255c3de8a9903ae267c1b0862d002e12c41ae813306e60eac40f8be5064204f44ea89e701ae1dfc39987fb032104f63468a6b15e214f44c2880508e211b404e813d0b82106c0cd857e86cb2ff437c435d91be226454c43239d0e1ff2005c94500150c5644c878c85fb303c3aa42bb912a31ca147c28f0b6d05960b285d11b1d090655c87bd064a22545f5817303362e4c06580b50e66279a0fac9d506d6066c06540159e7e00520e8cb59095905965fe82bb0de1051e5fe87fe82832ff461a413d80820a8209acaf502c904461f88ce8802b1cfc18a400b97da051c8238111139617ac7a58e2f001600545f3899f03d6386409a8be50d7a1c9c37d8f37111225dc3b587030e1236945f588111036200c429897312f6255c3de8017112a27444ea873303e605a40b9886706ba04f40d1907103563e1c0e883f907560f940a0832503a60c643a88247204e16f43828f9b0e1e05140fa8a671f8a09043c283f70df22acc59d8fa71f7a275c14587a1123240545a4851115ea1b9a120c3ab057e14ec39741f594e204dc625414192ae1ef400b889503ea17f43ba85bd0e0a0c340758b4b17f21154210842514f619e40a084ed0481091e5f5839706be02bc43e42418ea22a4a0a3c99f03d600545f38111026a2f944bb8beb1022206c40189cb0f7a275459787cf048e18fc0ca8365068e24a419089e717aa0a641ce8147064611cc48841d18de221146c7414183a200ba09ec13d17ce1db42a94111802a2f9c3de81eb133e05045f688950482005c1d58be512f625cc401881b16722ae4186862b0a1e1e9c3238a7b13ee29bc29383dd0a9626f42078523078e0c9437786e30222215402f831684832f944bb800f17d50866042807a842f17ac5dc41418f7a29fc5f2881b14ee27ec5f6413996b225aa00ac1fd0f7a00542398139026e206c5f24139802a11cc23684710f7a04e44ea873d02ce05cc4f3814710222f9209cc01508e611ac49c881b17c9005600a8527027225dc5f2413997da085c10c89cb026a275400a853b0a7214cc0a08739048214f43de895717d618bc55c87871572267c4888be50152200c14c867f1a1204e210cc0150a7a1ef4537881b17c9085e0078beb12ee2f920c3ca11175e0dcc17e8b788283005429d85270a7a1ef40f58957133e2fb40de83170c8e061c0f5899f0281061e2a38ab9030e04d409c867f10062f920c3c7bd0b162f9209cc139030e086420082168a8f2ae45368b3512d604cc1b943bd97da2aa4373418791720ef20c0c62b0bfa151c4944165955a21aa0a0c1c1072100564a3801517da2afc0de81eb133e05043738aa5175e2fac316878104be123c0b281810ee905060de8629075628543398321030e18b40a08beb0b761abc65d401597da005c55c8307171a32ec5f5825f0cea095400a85c089232a94248848e903f2f342848c2a9027185c31584b1166d1f8e25587e2900327ec5be47ff9d0e1ff621b8a868fef39a43dd450993aa14f42848a6c80eb091402a80748e633cfc39847f597d60a64164884a8b1f3d042c747dd8f320f223ecc53b07c11d462388a8489872d5c26143338ea22fb2197c333189a0cba3e6c63914911d7e5f381c10c3e082234bcf9b10c515060b582990a5e1f621facbbf17e50ed61a8871f0dca08bc32486dd207e40bc81384ab02d60ed45e7431596761d7c11ac9791ea5012e02e804b04690a1e5168f86817f1f1c024407b8022059a018c09d1311003e0078be48027185c564891d0a7a308a007c00f017e0c7c00b8031001e004c2ae8bfb17d100c633a8640801f02fc5f6807b17c61fd41fa831f001e005c018830b0d56020c2a083b3050e0c5440c89ed189a00bc02287c70c2e009c4468c1112521f3429e8a3e862b18fc5f4428780b62fa203dcbe9001a0042007c00d001e00445f4400f97c6255c05f8bed11c61a5c58087f5002e0fd40b787c70aba0c7c18a8c4d0dc21bb45f4863f00b6272411982b903ea0a1c0d1800f00f6051c3fe876280f72fb44718b0103fa0bf41c3875d13de32d403d8928801f005c5f4800f001a17045f34697817e2fb4007816f001a157418a8c4d002e28441b982fd17d218fc02d81f5034627bc2e08be6850f2f8c02282a1050e133a03dc29907561024054871700f60b1a05fc017017e2f8c19e8aa117d1076e2268696817f097c00b855d0cea02fc1fa8bfb17d102fe2ae801704be19d40ed86ab0fea1ef45f68be917ca18fc1b08bfb00b6272452187dd092a100c01880bf046601145f3833f075a02243e68473130224a4226884b0d6e2e5a3e6c0a1122a1f3233ac0af08e219d2171c84b08250b2605486b705c60b223fac7f50aba1bdc2bb8a4e8feb185c5f483f10c7e31ea018c1dd00610d8e22785450891014e5f481d5108e014c1b142dd93a60b744f347e58c5224723f1c56b0b8912b6256850e8d671acc5948e2f09251f7643e833d092915fe2bf8be88fb7225440e8be88fb300f43b442b985722fa23e4cacd0fce2fca2cccbaf0b311eee61a8a870e561ee621b85c28f4b14ac39747959c320d5473e478997ca36943c4478f86fe22aa3c4c8530d61139e60a8821025d00762a5801d07660ff215cc4eb09ce0ae2332c5ad079619923becbf310421aea3bcc3b9088d1dde0de87f68eeb191c31f8b3c8ee7) (q (ReplayFast.packedGroup 6 0x218438386fb1c5e36945df81650df209fc015857d07ca1c3c2f58f371e962acc59d8fa71f7a0a2c1d58ab90b7a2a644bd84cb08ce031411e80ad019603fa0a2d01506b902d63de832102d6244400283b3101e02d4483864f06e61c04281411387b610bc21a87ad1526137c19040ff87562ae45f3829f0ed2105c4e88145008a18ac335837b10ce30a2065c351208e02148388135202a246438f8827207e40bc81383c10d8a12ac2598a48815b305c22684270846114414c8a1d1526137c125831f05fe1f8422f405d80e62f9c288889511c62f944cd83ab157216f454c897b0996119c06287bd12aa0d84056807317ce144444a88e3002e2f944cd83ab15720d84042801103ea03fc02e84730eba14ec1d5889511c61ef44aa836108e611b463a875116021eb424e82410226125a02ec53b0faa0172056c0ad00e62f9c55c88e30a220d8444a89d503ea032c05781a3032a0d1c1908bd5122102b6132853d006201740c08d0901d62cf441b8b4b0cc900c655c88e3003e02a412880ad17120e5c01880a084cb0eac11e805d03dd08f62d580ad015107be0c08416815302a4275891082ab11cc2a9842b0b5a05145448a7081ff06042dc405d88a20a640ca8233047a08ec322842508420c7c17f824b15261f840d4401b80e62f9c288889503ce2f9455c807706c23864015805508a60994813801b010a14ec0aa401b852240541fc8f9b1f0e006400d88891c5e38dc4508c150e2a22544cd88611e6e1c1c37d870301fe0f9438785eb1e96363c249836515662cec7d38fbd1f8a275c1458919205e1c8c2298ab91cfe214c3de8955208e0eac02e853d0f06115c81f86dd071a08bc5f08565207640ac80d898f03de1f7c03e8da480bb225415989d5166a204c323840d00ba116a159c18103d90a4618489e113aa24a20f3cbe302e301cc5f38be500ee211209acab9112a238c5c689e1063a1b9c09a83b082ab015401e845303ea06042084077912a238c4aa820112f603143e38b8f157216f448284e7095a2e8c54483cb0f4e19a2039c1bd00ee14441b0807308d6152c47184e117de0c84552825115721474357825680ef144403b8ab9082501de1c9831280e70c4c4ab88e30a220d840de81e717ca138455c841306422a644bd87bd07ea07f41d58073154a0acc36280ad10822e2425084a70d4a027429e85330c5e0afc11d839703462d4c3088155160d01ce7e283f91f3600ac7a585eb07ea363c13787d30626144447181e7002e2f947178e37182a1c544cd88610e0e1bec79b87030e12132c0de8ab9082607f47c383e50e1e0d842708171202a26841d590710642214c3de904700e60c4c471851106c206f40f38be509c22ae42098321153225ec06289d5166a2d4c2158bef122210d405781f480e701dc2ac8da50d620a445598b3b1f4e3ef44eb8919076a02a41ba89110cb604dc238846d07c217040cd807280ef0c8426e847108da17040cd827500ee0b0c14c84c5088d10ae2a989f714f616b20b8cab911c60c341908a9912f603145c6864b0202154c5f789110ab202d4327883702e20e5a209c5e90c8e17f42198b3483cf0c4c2888361037a3f141fa8d8f04de1c1c1fc87d300563d2c8238f9b1132225444d8e1b03ce38bc27083731e6e124c38a85eb17fa1bec58187030e120e4c1909071191633ec3378f87202a39fc1b283e507562acc3878b3b13423e9c7de89d712320ed441489832036263c0f787df00fa36921c9c89911360dcc3de803f08a619cc1d584b10a12104a189c3f517c50b96020862907422e9a12ec3b305c9050e42f8b53167d00ae1898ab911c600ac0a18b8f0565050e5f2825d11c606f42a5851106c213841c98ab9005602b431481428627335c5f3414395ae050a015cbe504ba18b40de854b0a220d8427083930996041c02a85e9087a10ac05a825d020e11ac2a58313007e18ac03a802b1072193a316c62d07ea2f8a316ccd717cd10f64118773087a0c5a2eac741036514465f585110b6f2c945f2451195722fac2888be50736283c45d457f8f6a2dda2a9c4730cb514465f18be70682010439a44cb8996002a132c36104c9132e5f184cb01c6144419281cf03a607fc1ee852f18951446288889517ca2f8c2658b2517d60d844cf854707ba152c406831f01022da411e847d8a5611ac3ea8540847b2fac0ca847d0479151e47181fc8a23144426545239b4a01f204acbe700820252288cbe317ce010429783dd0e59132e2658be50f8e238c3b18895018a206c4bd8ab90b7a139c4228be289cf27ec2568a7089972f9c1fa8be2818b238c06242d99d2a0b6474944638032006c23144ad971e20045d182b688773cdc00a414d829a2fb21decbed175e0ef2218cc690d65106e50d87e6881f1a5c4c744019f0e0fe4562419396a62d0c0c943fd8ab2328c40c4161910605821fac0410a760eac06b8c6f161d053e0a7852887e32f9c70c811f07e90e763d6819b038d0e5e5f68837106a19921c9c431087617a41fe435da04e17ac22b84ca866b17547c7430b9c6e139a0a3ce7f028e2faa151c6f110422ff2148c6a90ed60d943e98e190de21be2099c9491669002e5f681330016238c0fe852712ae1ef44a681d707ba005c2358c4b07560c2c44a80d507260a8c253413d86c2005c19a413380160d745f688e315722a640fe813306e6) (ReplayFast.packedGroup 6 0x2140168be506b627ec1ee88150d1a143c47488e70daa28a43238af30d0a0eac1b58c6f134e07c4405808b0456291c2068043808606ca1b8c21917da21145c78abf1975026e2ca869f0136105a1b2c22b0b750d7e1d4879e86bb317444b8bed171a31744488bdc843321145f686eb17d6004465f8218869b09b446e835e868f1bdc287408781c61eac0b381ff010d0d062f3811c854f2fb45038ab9054d0a7e387829e864b30c4139826084a3079c1284323839a08ba159ce411c8609643f3825305650c7e569903f0dba1c444c889a1203608f481583d0863b2a9c4388b9d16921bfc4ce8ae90a1e27e4577868486271914189431992fa2a5c261412182422654462431386d22c52184c1a90a6a1292150c2a10d650c1682386dc85ff40fc2d442e583aa075c59c42e392ea25f45fc42df8f8a1bca16dca7d12d22692165cacd1cfa1aea164c63118f50afe4f386fe856713ec27e8bf6853f268414f42a380162fb4471885685030fe438888d904e60a02132c1e704c90946128822e85432084242412f853a329201ec03d08a61032047c12f1042023a14fc7a905010a463908229071e409a112d01b04490a0638e89d703ce2b4c132c22f207e0942131c9a113ae098638e8ad303ce40fc13582518dba0732123cfb90501090636c903c847b0f5c38f423587ae40c2114c9190e3d089648c903084033ea47df41fd9f4e1c4a0fac7070df907be38386fa83cf41c437241cfa0e21ba20e6d0710c91054e535815314d906b655384d8820b04142f141a3977a104a0b4c4cd02d106062cc8bec82e31e3c5f6410d821604320b2c51317d903ee36180fa82af2a541fe401d80460072027c56b009d05561648bea828b098c33a411f812a1ae2089c61d06990386474850c80230f6c070400d801a0042062c1250dbd025635986f0811f06b460a401b9a02317a005c01b0226320c005808f010a188c1d581cc811f2fb404a8beb0d3a002c089801b157e32ec45d837302de188c04787d88017006c0078be317d62fb404a800b0f7a047a04ac1130036051404a808517ce15dc062409597ce05141a08bed11c607f400d8113157e07545f58cbb175e1abc4208c83012905160a28beb001e006a0a2cbe317da044c55f88bb141e0e6c5f241138036003c5f583bd0036003c089413593f6258a089cbed02262f945f5869d175e255447189770596224c1b983870cba09843cb88fb07a9047e44a85d50a25044e1838be681ff185c65740fb86e208a206bc56b0d8a0edc2f387cc8197026466e40c5853a035a05ac26f1c6e10c435882a3064502b63558504813731c414c407d823e233420d401b80362fb2025cf9b009501de25589e480e715642a580fa80d7152c1ee8a4480971b6c0258fa680bb3e6c1fc870e80971d1c11a8754806338bc37a402b87c60b9200dc01b0a2200ac0398be712aa225455c85bd07ba16dc018804b08d62f8c1b0854b0996238c00b8a9917ca2914192897b12e6149c1d5846704ca03fc11e80ac80972ae44718b8f10022ea45f1889512aa1ef454c89fb18f21b345f28973106e026a018c5b707ba0d8412e854708fa20340ca831f064a055c3a5401b9c5e01cc5f38511005617ac79b8895157216f400d895511c60d847e28e1911121c1c7a590471f3616dc00b8e7f17ca1f1c100807712f60c9418c81cf03a63e1c3a883f900ba214c0258055042a369435e8e41177e1c5443083650df61c0c2be8ab307ca2cec3878fa71f7a275c14580c50a7614f46c78783006202d403e8457048e409c0359015026903160398be712aa238c2888361003622545f283190b6e08943a58325182e100c02a84cb00ba119c03b83ab039e074c3a883050fc208044bd80c5157216f411e8113019603fc213842308a20a643648a92809701740398be70a22238c4aa801717ca01dc1d5801b112a073c0e98751060a0c943f08319040225ec3e385b7157216f41b0814500e62f9c28888e312aa005c5f284cb00ba119c429802b00ee0fe400d8895039e074c3a88f8706320c9410087c70b6e39fc70c88891c5e38dc79b8ab906c23f1438390471f3600644508453182a0a4438a8861202a1bec381804b0a7614f46c787830926115c1b280b5048e409c03585228097114c1d58751112a238c4aa801717ca08044bd80c50f8e2ae42de836103de27541ed836b166a153c40982190d2a191c206809d00960a846828837141e026a0a2c1450a7614f401880b502aa0a642038409032a1d2c16d82df016633e417141559a12060459e80eb16960e5a0a2c07317ce14444718be500ee0eac00d8895039e074c3a88305064a1f8418c85b715720d8411e811303de0a640ca874b05b60b7c0598cf91095044e5f28077075611bc1b540b593aa0dac537869510122ad202ec17117c5006e47181e70f7a14440398be7112a2f940628a9912f601dc4cd8ab90b7a055400d85eb1e6e0fe47c38e2f0996119c4aa83611f8a3864444870700563d2c8238f9b0756017460b805b1b4a1af45df81650e2a218437c86fb04fe15f455983e516761c3c7d38fbd13ae0a2c08981a30a7614f43c18031015a02d41fc90471f36137c18f87ad20e204d430d8144816b0c8405a83d920e2405448c83b4834714440398be712aa238c1b0889517ca266c02e8c1700b6044c1fc8f9b1f0e386444486bd0e2a))) (q (q (ReplayFast.packedGroup 6 0x1acc73883ab00ea1f9c05e87bb1c5e124a05ecbe517d2008c5f18bed17ce00c429383190f621aac43d809d075616bc2768f9b07f217ac7a5826f1cd2079470c86b3075a3aa42b087091f0e0f9438782a300ea1f0460d8ab9204e4054141843b0f5209cc79b87df1e7e3e3c7d180bd0dee411c1fe88310f2619f44c4892d124a29ec5418a5d17f22d4c1a340bd8a960f741fc8a45034e03cc0ce90470a1e0c943238c5506a102ee50489c280632fb45f18be507a22fb45f48031004501f67348e190d6639c45f3811f04b608aa018c3ab0d560f742a580750b5e13a427284b9097a111c0638451031200c437186ef05ea281c4e2856701a500c62288a0707aa0c4c2b382f5138a034a011cbed175e363c1378e6903ca386435987c11ce22f9c2f58be5204e3d2c5f4841317c63f143d8812b1e6e1c0c3848ab9075a109418f8ea91f0e2acc1f28b3b07ea008c136825f18a6099c1348567108239f4018801918aa18fc823807d156d00c65f68a0f17ce28440f883f50bd63d2c1378e6903ca386435987c108263cdc38187091f0e0f94355901506ea00c41d5863f03aa19040b7805b06e624a40628451089e11340c68505113a16ec64b86070bea1f843cc4031a08e01bc81b83bd2071008e80a90271f8a17ac7a58be71c322fb45f18be50f622fa40958f371b1e09bc73481e50d661f0455c831f156610947c38b3b1f360fe43d489d715a6104c381870907ca1c3c4d088530046228462a863f208e094480d8a691b4a00c43ef40238bd63d2c5f38e1917da2f8c5f287b102563cdc1378e6903ca1acc3e08ab9063e2acc2128f871676104c381870907ca0eb475486ab1f8a2ebc813901506ea10d401186e107a9008e5f481d50c7e2f8c5f68be50f6210941d586ab004614f438b8ac90122025c228844f11c20a64311818900b616ec64b85f50f31008e5f18bed17ca1ec4212855d17d218fc1d58ab90d562ebc1db80bb0c7e008c22683b3195a0284494890713a6024402d87a2817714140c489bf0b7615dc2f880bb017a029c2fa85ef069e0aa465380910a6608fa21ad04700de40dc81c83510bf217ec04b84eb0a0a26141db43f5a02a3e6c1fc87a913ae2b4c2f58f4b04de39a40f28e190d661f042098f370e061c247c383e50e1e26847388be707be411c03782511c5e40dc81c901b09262c6c2fc8a6908160fd21eac33f0fc108fe3cc823e876f27dc504884086eb40547cd83f90f52275c56985eb1e9609bc73481e51c321acc3e084131e6e1c0c3848f8707ca1c3c4d08e7117ce185c823806f04a238bc2af901b092623341fa8a68863f1ec45f68baf1836158c75489870512224c4478a0f0b4504ae5f68be317ca1ec402483d517d901f67438f371e9604ac03e87de80c32f8c3d88a7f01ea0182115ca8709ee01f673487bb150e172c03e400380060eda095d015204e0fe47cd87a91f0e3e3c7d18c3115a61c3c139831f14d2115c1a8822b0256118c36b8375176910ce0bb87cb06510c5644d831480eb1aac04b84eb08d6128201fc453007e01d2138c27107f2091a218c03f06761cd2217ce69186a0ea2213c42717d510ae246849114a61a6a213c33b0c52062c12f83ab0d560d5456785bb004e30da20dc8b7083510965e3891e8717104c1c5870906a2409c80a81e51f0e0f940378b3b1566306c3e08e2f090909ee1ee8447018e0bd413d419d83aa188c0ce44239a122fd4223442193ea22aa20dc3ab0a4e0c1c1518622882f17cc2dd43f797c60fdc3a1896512da1c2a209c1e503dd102630b83df074e113420b40638d560eac03188e1137e306203cc07902d50ede23183b6880f405446c86d313ae2644569901b04a31c843f5825087fb0fe43558c3115a61c840f3822f039a1b7481f84570a163262132cf3f0f523d4c4eb8c0f180a09921c3c12511e20e1a1ebcea915990e6e29382a281d70eac81b9039073617ec58d8b1d025605b42818175053203aa1e8c3d1022e0f5a1fac7bb0fbd0c967cd8f8f00960c921f1cb8117290f8619f884a87af1e6c34443d59412215a1e8cbb10f361a2447883b480c30fdc030834f0e8509963888991134209921e5cd8f0f122f8a1dec5fb0bf214120d3c1a700d501a603484d6837f1aac0df43b78d9e0dd6734855f07ee22841ba43b19cd213e427a83b10f9109ae80a902713ae2b4c145872103ce09ac0e686dd0fd6406c1fc8990876b16cc5cd43b185b2286424343a9988e1ee42e743259f460c920eec6f703ba03cc1e44265a0360992193c7b318660c9c65c891e873740dc22b859107270b5458b438d83e6166a0ebd03f03ad0dee55488ba86eb2fcc2e58acc846b407411a42938c2e0eac14943718d5e14121b2cae50d31099611a823d04c907e679b81f8836f0cec0db431d97ce185c355888d0e9a188a151c47908dd0a7e503897e84571c84326421996921a3a016c3f50059075e1148b6c81371a842a8406f9f360fe414f402d908a086455f8be717da0a8c016808b17d60d841b8826d11d2239c11581d117ca0a9c4fd81ab063a205436a850f154a191c57983ab18aa0dd45f5836108d6203408380a90dc61bbc0ca84df159601bc3a581d701360d921bac68d14521a14405807315fd0dc610c8abf06b62112115c6071445022e5c788dd175e2002016c84504322afc5f38bed13aa18241b88beb06c2) (ReplayFast.packedGroup 6 0x15c41d58be50d56190c5f187b10046007c0108097078213ac2828717130a11cc3a88509007229c2011cfc51f0e17ac7a58d8f04de39a40f28003037e38643598ea90ac21c241f287c118360eac5f18be510a60e3c80a8023208e3cdc0378be317d2000c5f284ab0f621aac4858049140e274405380d1157e166c5f5825f06c21dc2053c11d02d501be7cd83f91b4a01f421d826480c3025c1788501019d0176321805b07e607ea025c6c504be0d840d082d5059d008e30b87e2800f12ac2f0816a80072fb4001800717d22ae40c5833b0c5206f40be825d009627ec011404b83160cec31481bd02fa0eac35585bb0b6216bc2fa85ef0be2029c2728d010f320c3c1a14031837a0f7402d80f30fd9001e5f48bed17c62f943d880030c52062c19d81bd02fa001c4f6891f13f615644ea8ab9124610945f58361084e305c4ee842a804718a40c583ab0d56105a003cbe90006062c19d8629037a05f45f68fc50fa617ac5f290271e9640546c7826f1cd2104c0f28be31f0e0eac35583070b762afc01186ab03160cec31481bd02fa1ec40248a071522275400385f2804700c455f86ab0e9a062c19d8629037a05f41ef863f0c46016c01b89290cf611340114031a08e00c41a8804b1c361acc73887c11e6e1c0c38483e500de2cec559842f156d012e1a890471f0e2f8c7e28bed204e2fa480a826f1cd2104c0f28f3700963aa41d686910e061c241f2806f16762acc37c8e711c5e0a82025ce69071500c6355801f0042008e28284730be5001e09b8c1080072fb45f18be917ca2f9c00180231572001c5f5803100963aa444a85bd0f5e097c1b0877113f629fc05e83c507c61fe41e38989008a02741ee83ab0d56149c2e68624809739a46c78e190d6639c40038e7f1d0e2fac21b8a8717ca2f9c0118be317d2000c018885304de07943e086f907ba017482387df1e960a0c79b8f3f009617ac209827f0afa30f412f8f9b204e405429383f90e1e09cc07586ab17c61ec453f80f5206e018422b80630b4e0e4a075c71d03ce08bc0e686dd207e2b4c5e58c21159a1aec6d240bd970e1b3202ec00717d62fa412f83610ee2000c5f68be517ce008c55c842113ea2eb45f18a7f15221ec412e854b07ba28bc51289891072176414c816b018e01541e184d108d2108a018c25f0c7e03fc37b80890aea10ca012cb530575008e5f68be900062ae40038beb06c2097c35583ab07ba2f9c011854b0b5e01d43b880c709d213941908299096e12d402a8c551a120b1c31a850f05a215440d3402386c20eac29382a30dee003c0ee819c80072f945f38bed17c6000c4f68a970f622a2453f80f507ee11ec4fd8fc51b1e09bc73481e51c321acc3e08e71000e1be473f8e8717d610dc429901519d6008c53286bb1b49008e2f5826f1cd2079435987c1082639c437c827f0afa30f479b8beb086e39fc81387df1e7e017402589a113ae1c74569903f03ae073c815822f2036073420786dd1842411c0078ea9159a1aec6d2400384de39a40f28e190d661f042098e71000e1be413f857d1f0e0f945f48fc51cfe3a1c5f5843717ce17ac8138f4b202a008c0128be9000e2fac1b0825f1c322fb45f18be50f62409c1278049140e2a4442b853d13aa231c7548002804b3e6c1fc870f13423cdc5598b3b0f52275c5698025202a2b4c12f86ab07563f1421b83df0c2e18fc00786ed0c0e315475485c5150e1f7c534901b2056075c81c854306a217dc04b8507138a14cc38b4025a08e0944037901b206e40e453485f916361f7c2058a6517e638bc249402384de39a40f28e190d661f042098e71000e1be413f857d1f0e0f947e28e7f1d0e2fac21b8be70bd6409c7a5901500463e6c1fc870f1e6e2acc59d87a9004a3aa4007904704c609ac81b90391f4617e458d8f8f08161f7c5328bf31c5e124a012d015204e3f1401183f91f3617ac7c38f4b1cd238643598e7104de07943e080070df23cdc5598b3b0f52275c569841304fe15f41f2870f13422fac12f8be917c62f943d88e7f1d0e10dc5f38a8707ea1f7c7c78a691f46406c135902b208e075c30b85a1058a03aa011cbe9000e2fac1b0825f1c322fb45f18be50f62409c1278049140e2a4442b853d13aa231c75480039f0e39a43598e711cfe3a1c5f58437150e1f7c7c785eb1e9609bc0f287c10df23cdc5598b3b082609fc2be83e50d560eac7e2901507f21dc438b8711012e268414c8ac9208e0a0420383511c5e124c0014007817a2fb40118be317ca2f9c55c8baf0f620c644fd8a7f178e29dc1f18a1f01ea2a24012834716a62fe43fc82e312ca1d0c33f874118161fa40b68477000d00965f38be517c62fb418c8ab9017a27ec1f18baf143e1ec453f8bc714ee2a244c683ad1d5239a470c86b31ce200943dd8e2f092500962f58f4b04de39a40f28e190d662f8c5f28bed17ce2fa401183ad1d52158438487c118363cdc5598c3d175e2ae405e851d004a00c43ef8f3f00ba4054018804b04e62f945f38be900462f8c5f683190f6202f453f80f5178e27ec53b8a8907ee2ae45d78a1f07c6197c28e826d1f360eb470c8853204e363c1308bcb184204ac12e8ea907ba39a431f80ff18aa15d46d282f308660b2a095c50f16a61fe45178988804b411c012863f01fd02f60118be904ba2f8c5f28bed17ce0eb47548e691c32)) (q (ReplayFast.packedGroup 6 0x163c19a83ab0ce63e8c1908991094e079c1129027202a190c0d086c5078229442cf800680373d2c3eb8bd71f4626440f3902703421b1446987f10036067a159cbe717d61ddc5f44291847e061a112c1e7044a409c148838f05650b6e5f681ab123d0b3e4c8828b03cf309439081e7045e0734167891705b50b1e2c78334857b12241638b3b03fa1ea44eb828b0e3a079c11781cd059e30944c88fa317ae3cdc2c7422995a608a4159c1e7059e0c8a132c3f9057906c63d885b31355058e0d88be282b71ec4398801505fa3e1c3eb8a7f16c63d2a09dce191e6e3d2c7178be900fa1f5c5eb813b1f4630844c884651f5e13e4159410f97d238bc3e984648217056c0b18264820b043c08581048147120c13480a2822f2fb408b8386854309bc1508be885c32fa4354830a83bf077c80e8586839f41040e742dba0820c1216ad0410b510b4681f81ce859f40fc18242cba03a40aa163cf410e7d079e82381e683fb0f940fe42c5987a1c3a15ec70d0e21025604a8b028577303c7c84281871a2fb20fdc28103f50ab62048498809b01345f4402380462fb2151c3e317d90a563be8be8821b043c086427584ea304a142cb4b05b50a0604785e484fb0bd46658185055909ee5f68b7f174a197a0c8c28507f2091a053cbe90c86114c02a8cd5014e21f2002cbeb04be00140c8426b8c261412132c2bd14f629da131ce6917d2363c1378e2f054239c46d283cb03f503b61ee86f70c3e06dc076853e80af0f741e0854b09c6015c32942618f7a23dc331408f811e2fa212dc36115fd08265f38629111a06f4104833b0e6a089c2b880d507561aac3a88a150e9a0ffc25980bc809f0754027419197d22fac0c881a106c2012c4f442518666299c1ae424f87560cec06a8a148497188c63d423f9f360fe43d4422b98ae1fc43d6420d9c5e2fa45f18be510a601320fdc7f70fa601f20eecf9b080106e65f681b90cc107661fc8c3083af2fb4557866083870dec5f641bf97da2eb45548b8b13ea236a0dcccc90cb906de37b81b683631e2c22541a98ae62fb20cec7b117c906665f68b8d0d8d065e4c885dd027506461b08b10830f3e6c1fc81b082fb1ec45f24173825e275a0b6c7b30f5e0ca209dc6d318a104be1fc88d882572ffc2518c63093d01c64cf807081370cec04d40fb954e2d6409d409b802e2a8201cc019007101d67348e191cfa1aec5f58be70ba61192031c8690135000e0018bec80732fac010876718822e5a001c00317c62f945028038809b363c6d283cb0ef900e607d852700d22f8c5f48be500c606fc5f389f308d600e41d68beb0d8a097c1b082e10ae21f2c43e885d16ed00e61d586ab0b5e13a4272807513e601a42b887cb10fa21740b3804d095616c40cb81890b76188431380390dde154402f82e681f7018c0df8be717ca2f8c00180f707561aac1be87b10e2e260404b809106e605cc66b86170ad60a7426a40eb8c7a03ea031c00317c62f94502806281a32f9c12f833b041a2b3a031c06301a2000c5f483ab0d56335c5f38227086216c2031c0d117ca2fa430b8c2f02560f9c20d8be70756149c30b8c2f0d562f8c5d78063157e03ac3d788ef1176256c4208a59194d03ae37b80690c46185c1d586ab03ba0da41ac85b100ba0624075412b87561aac2d880ff97d60d8412f877081eb0d840ee40eb8bde16ea068cbe301a22f94502800281a3034455f8be317ca1ec40018be90d5603ac66b820501022d8c4c08be70c56070c2398227031619c448a40eb81d62fac12f8be906c203441d586ab17c62f943d880030ee20df43048b6313021484239891481d7000c5f28be30f62034455f861707561aac18e80f716b20df44e58609130222b40c387170a3e283c1b98b67135e02740f8809b04fa140c0c888b3085103465f2800317c628145f18be50f62000c35583ab060e2f9c66b8617113a060c1be89810e2e11cc048812e819f0244050406387ce185c2938062817b1aac0b38751052a141204dc891018901a61d5839a80bb1aac1ea81a904ad008e47b8a0d0cc1000e5f680d107ba2fa400186430ae2008c1e089f30a9601740ff8c5506c6111c3d5816708a202f437786e305ea028c06384ab032e06240dc80690496026a05ec57113e6293a034c54b078215c402e81ff13e61eac0b380a3018e06241ee844705ea09ec06782a90d6a01a2011cbe30046000c5f480d1017a15bc5f280eb01ea114c22680fe81eb2f8c011800317d203444fa83dd0c8603d207fc6430d82267c3d88a9107a215ec0cc40f587821fcc22440eb84da097c3d58beb02de2ec41da40bd81a22fa4001864317c6008c1ee8be518aa02f41e88bea81a3008c5f480030c862f8c4fd8a7f07821fcc5f287b113da1a340ab89d500aa277406881a104be0d8436284250ec903465f1802317ca1ec45f1842517d5033e19b83e0817b012c03b406f86d62dda011c00317d2190c011805508a6029c1d5806f0a4e0a8c43e85710f9615fa037c00317d215c4321802300aa114c1d58be317ca1ec41e08c5502ae11044ea836b14de076403740a787760f6c222406f8a7a11ba011cbed17c62f940118003037e2f9c5f4806f075a2fac1b082d504be2c42037c1bf17ce12ac1d68beb06c2097c08e81988047000c1d58be90ae2008c23a8527054601740b3403987aa1f72011c00317d2) (ReplayFast.packedGroup 6 0x41c7a58ea90bd61f5c5668bd718420382011c0071cd239fc6c78da517c62f94429808f0f222fac21b80ad052a299479b826f03ca1a44623800312423e1c00a805717d22f9c0688be917ce1f4c70d80071cd239fc6c78da517c62f94429808f0f222fac21b80ad052a299479b826f03ca1a44623800312423e1c00a8057154e03a407789e71c5e008c1d28c21058e0382068cea90eee2b347e282c702e501de5f48be70fa6386c02b80071cd239fc6c78da517c62f94429808f0f222fac21b8bed015a0a54532826f03ca1a446238a051e6e38bc7c383a5002a0b1c1484057800e2fac21b8d8f04de39a40f286911cfe36945f18be510a6023c3c88c47082609fc056829514ca12bc0018aa701a233147a585eb0506015c03b89211e6e3e1c3eb801517ae04ba03bc057000e39a473f8d8f1b4a2f8c5f28853011e1e445f58437015a0a54532826f03ca1a446238003154e03446628f4b050617ac209827f095e04e4145823f05fa3cdc3eb4057800e000c55380d1198a17ac7a58be317d62f9412f8e691cfe363c6d28853011e1e4421b80ad052a299402b89211e6e3e1c3eb8bd7020e3aa40a3800700062fb402b89211f0e39a473f8d8f1b4a2f8c5f28853011e1e445f58437015a0a545328aa701a233147a58f370fae17ac5eb8ea9159a30843698be90eee386450388ab0d5e1ec454881371c5e097c03b861319321f9c0c84147959a3f1461086d3032e01da083cb49154e33cc07480ef13a20afa02bc00700062a9c0688cc50bd63d2c5f18beb17ca097c7348e7f1b1e3694429808f0f2210dc056829514ca3e6c1fc8077020e001c0018aa717da03446628beb04be2d24053800700062a9c0688cc51e9639a473f8d8f1b4a2f8c5f28853011e1e445f58437015a0a545328ea9159a2f7c5f480ff1f3617ac71785270eee007470c81470c86015a0a3d02703ce0eac355814703f20aec7d18f3704e1041e7e289911e6e3e8c3eb8bd705763e1c610810707ad029e67980a713a62744533829680ef2fa45f581e7204e1b1403b4147914230643f3412f84ca04bc14541399f360fe42f582c4820f2fb4130872881a32fa40038beb17ce000c355818b0c521d3444680d1023a164c12a801102cd0386369812f03b1035600882550b81008e5f68aa7175a008c5ac8139167e321c412837f02e22b6446a40b58ee20b32057cbd713ae3e8c16740ad9c5e0f2a054ce2f0541029e1ee8be917d6001c0018aa716920d8416b8524800f001c15340559cfe2fac21b81f4800f001c0058be8805300a45f14007854e001c5f2831917c61ec45f68ab911ba2ebc1ca8cbb0cc2210441f8b89141e01544b3816503e21d042de8397005101565f68007157223745d78199107e210433086eb202a3aa45f48e2f0bd63e1c1fc8f9b17c62f944298da51b1e09bc04787151c36025460d81ef04fe2f9c3e98ab1095e31fc0de87b11e6e005411f827300363f144eb822513223e8c5eb87d71e96162c1274029851e133a00dcbe70c520eac29383dd04ae2964653834f01a9001e1538be50036001c5f68cd71e963cdc754826f1c5e0a843b58c1b15662ae45f18be902fa17ac4b3885300521f5c17e823f030e2f5c7c389fb03560a1463c86d5193a143a00dc0070bd62fb466b8f4b1d5209bc71782a10d7e1c247cd83f91e6e1dac60d8ab3058a2ae45f1896717d22fac053901500362a9436286d5204e11cc4fd8a0f14223e1c0f88b3b047e09cc1128229206e40e42fd8b1b163a17e420580551c5e0a845f58147092638640de81a3015901563eb8bd71f4626447e28be50a4e0f745338a5916720f34022848a80372fac12f80a7202a001c2f58bed19ae3d2c754826f1c5e0a8435f87091f360fe479b876b18362acc1628beb17d20d845f18077204e2f9442980290fae0bf411f82730452089481b8acb206e40e458e8b1b07562f8c0be85eb12ce0fe47cd850318f23e1c5eb8fa313223f1429383dd08d6041c0f680a908a6015431584571a12006a053cbed1572001c5a480a7154a0f6436a88e71789029e5f68b8d000e17ac66b8f4b1d5209bc71782a10d7e1c247cd83f91e6e1dac60d8ab3058a2ae45f18be902fa029c0038b4917da335c55c8beb17d20d841ee825104da239c4748abb13ce191c1728c5509be041a053cfc503c6029c5f583610fe201dc13682770456154c25987ee814f0b6c8138f8703ce26447d18bd70fae00a44298be480ef2fac1b087f103420b0c2da80af0966029c03b40299b1e39fc5f580b51b49006e0708aba800f3cdc5f48ea904de2f8c5f38e1b0fa61acc3b58c1b05663f140be8bed15720b6c7c3800713ae08fc00a81471c5e124a003cea91b1e09bc70d86b30d7e3cdc3b58c1b0e6e0fe47cd8be317d22fac0be82b317da2ae416d8f8718fe17ac7e28be70fa6078c003847308e211b45f28ab71302051c7a58bdb17da2ae41b081e7044a409c80a8643078209d40cf83330b8200a4260834c800f3aa41378e1b0d661afc79b876b18361cdc1fc8f9b17c62fa45f5817d05662fb455c82db1f0e31fc7e281e30bd62f9c0de87d306c238bc24981470036386c3598ea917d22f9c3e98e2f0926051c5f58361056209bc35f8f370ed6306c39b8be302fa0acc5f68ab905b639fc1fc8f9b1f0e31fc7e281e30fa63cdc6c78be317ca3694429837d0b12)))) (q (q (ReplayFast.packedGroup 6 0xd6c47c816280bb001c00b809b028a181c06a405397d6001c005863f07be2fb45f1836104be27ec27782b480532f8c4b38bed072a23745d787b1157202a40b28319100e225c186883f10821d040148837106a0e5c3d38b530ca9006e2ae8bfa802b0ec42f58bd880172f945f480150016000c05e8bed000e003c5f588ef175e06e45078a1117c61ef455488410d56075420a875f044e082400d8052802b2fa45f2805d000601dc06780ad00ba000c5f48be500ee001c1ef8beb01fe0054033847317c61ec435583ab000e162c5b185211229019e5f18be517d20174001807717d600543d8898080bb2f8c5f287b117d2001c2ae805d0332019c00381d50d560eac30b83df17ce223430c833b03161eac160858b178101765f68be317ca1ec45f4800700ba02d437b80cc816b2fa402e80b517c61ec45f68135034e034206bc4910a0a11cc36a40d194fe27ec10940bd802e001c5f68be31716152404489fb17ce053454640b5800e07545f583610c7e100c54d833f05722f8c3d8825f17da2d64066858b0a9602f4235874f016a293c0cd8cd4819f1aac003861703aa2f9c3af8227111a0cec18385770172250a033cbed15522ebc5ac89cb00c62d245a088970b460dcc1b2823680a71aac5f68aa9175e2f8c18188410cc22b545728915142210642ab8ca880972fa431c804b00a615ac06b84ab021205aa00ac0070dee001c0ea825f03d20d841e480eb01ea03c400a405d8d56001c5f581770c2e0d8412f80ff03aa2fb45f18be70ebe223419d83390462062c19080a7064e019c489809100b903365548a9516b2272c4c08881141e086205ec00717d2075437b8beb06c20f24078825f10de03d45888639009606844ef89e9051a19dc3a283990eb1017631180bc802b188c00a805c81731d4406740af97d6097c58c40ad97c603dc0b240a997121b32053c46d08e20e743a8402385961c840e78023045d01de5f68b8f17c627ec09a8c49139a271c4d34023839a0b5481d82410912405200ac00707ce1854164400797ca2fb4003802313aa2f8c3d883dd0091001e0038bed0006005401189d5154e01dc3378c431422283c0da8add166d01de01183dd1f8a17ac6c7826f000e39a40f28bed01521f047548c1b0ac22fa400180150f7e0fe47cd8f87175e27545538be317ca3694056885303f612bc03b8b4919ae018c2878c5d1e962f1444b8f37109a0604036902715f62b9434240779c362f9c0038003002a1efc6c78ea917c62f9401183dd1f0e36945f480ad10a607ec2f580770412409a033c20710fe0fec1ff80b8804700540038003154e2f8c0118bed175e019c42b8a071412213413d8b8517d2089c2878b5316ae2f943d8879d14aa2a4408582e30cb1019e0038003002a1efc1fc8f9b04de39a40f28bed01521f047c38baf0046220c553841317ca02b40a083a904fe2fa403382271d522d2466b8063178a015c7178f4b0afa21340eb843b009a17ac63f8a0911e608fc5ef850f0dfe2f5c0c38fa305162b943428afb204e079c368824680db10ec3eb81fd17ae3e8c1008c31059d019e5f18015075a089a026cbe317ca214c6d28a19110639a46c78acd08ca1e54026405782821ff42e1872a8047008c8138007002a000c553805716922fb45d78063178a21340eb88f315760afc57d8ae50e31015e0119027000e000c00a87bf04122fa2011cbe50046015c0338015000e000c5f68b4917c61ec4548885719ae281c5f488f3141215e455d804914ee1abc323846b0459019e00380030f7e005202bc02317ca00545f18bed00ce01b45f68be717ca0054011879d000e000c5538be306760c643d88a9110ae281c1368a090af209ec02b8a7680db1ec45cf885680cf2fb45f280150f3a001c0018be312ee1ebc036866f188623bc0668a0d14162dfc18a81ad0499015e5f48a7b037a21bc0f58659106a050c52a40239b1e09bc0038e6903ca36945f18be510a6023c3e0801500062a9c2098f9b17da0fe402b8b49075a3aa460d81f7004611ac2938007002a2fb402b800300c62d245d78aa717d21efc1028bc50af219843578a0904d6143c3238c5480473f1401182051f0e098c7a5857d18fe3cdc21d85eb0fae08fc057405797c62f944298da5000e363c5f38e1b00ae3e1c2f5806700ae2f9c5f4846b0a4e06f4127406780ce01de5f68fc51b1e2f8c5f288531b4a001c734811f07f23e6c13781e5011e1f0400a8003154e104c60f85cf04fe12bc15e810f1d5219bc62188ef141e284456e8ae7036a0b7459b4057800e00543df800280470054003800317c6018c0d84015800e2fac21b8d8f04de39a40f286911cfe2f8c5f28da510a6023c3c88c47015a0a545328057002a008c03b800700062a9c5f68cc517d6097c5a480a7000e39a473f8d8f1b4a2f8c5f28853011e1e445f58437015a0a54532826f03ca1a446238003154e33147a582830bd6015c7548acd17be0bf411f818718420aea03bcfc50bd6275c79b815b047d008e00a80071cd239fc6c78da517c62f94429808f0f222fac21b80ad052a299413781e50d22311c03b8f4b050617ac5f48be70fa6386c02b8f370fae0bf411f8187057630847178584802b015c0038e691cfe363c6d28be317ca214c047879117d610dc056829514ca09bc0f28691188e000c55389211e6e3e1c00a8023198a) (q (ReplayFast.packedGroup 6 0x336a050c05f17da1bb43708e431c82094c12c8883114211cc50389fb0016151404c8bf70d46028202fcbed0c0a183437686e11c86390412982591106017c22480af08e6281c4fd800b0046319442588c1053102be306805f17ca3904302843f0436087c22486ed0dc21bdc721825304b2220c1b182f510960a6405781a517da2ebc3e98be701162ae44918319107a19843578a090d1a056404b898d134629ec5f14039954a2ebc01c405f80be1bdc37686e117da390c720825304b2220c45083b907661f9c55c892309e202e45f6808b067a024c301860f17d601fc5d7883d17ca19843578a0912961a340c189850936048a05cc00b0006248426383711155017e5f68a0713f62114005401b811639a46d282e10f22017c39587d3003500d60ea813d10a100be07183e9006a074c01740b78bd62f5a05ac531068902c6016833d17ce07141078c5b039200ac0b34037806e06242df40ad80061d4c0058be3161204fc3e840a997da2ebc1444095812a2fb2053cbed0d260eba04dcbed142223dc3304095975e0e0a048c02d067a2ebc0c486ab0bae09b455c8091001a2fa2033cbe900cd024604c88a90f56210428e85c6811700b4018406797ca019c001800b11de1162033c02d01320cf4355806711522ae40458be7030a06f415280a5062208ea045c8ef12ee0cf404588a9175e248c1348267108218cc5078a110eda02540628879012102562d1816f0b8e059a048c18d05dd022e169825f0555019e0558066809718ac5a483bf009501f679b85eb0cce1c2203bc7ab11fa059a03ac25f023501a601687a517860e8c3d5406781660a92031c25f0e35017e6d28be51cd2015c54386b100bb0b641a4405384ce2cc2027cbe7069618ac1df852c809b07d40f785df1cd20792014c0e30051012e5f384110532061445881e1055d00de05884808007000c018c2a7001500b60168be880530d4c6508be48047026423f86a30611006e6d28e19177e0fc46d28be517e6058414a40138676072c3b7823080172f94033801b000600a45f6800700160f7c00d8be90c7e000c55c855d0d5631545f580ff0046006c0018be901fe2fac5f18be50f62019c4b3800707be1e2c63c80131072176414c402386c2097c04580d700b6323a00dcbe90036019c5f1895b17ca1ebc029803717d9006e0058f4b1b4a2f8c5f2885300623aa46c78be900a6066403e826f011e1c5470c809518362fb455480b71f0e10ec11f868704fe15f4141813900ba3f144eb828b07f217ac7cd8e2f003601d45ef8bd71f462644011800700961b84376848900163d2c6d28be317ca214c0188ea91b1e2fa4029819900fa09bc04787151c32025460d8bed155202dc7c3843b047e01747e289d70d0e09fc2be828302720a2c1fc8f9b0bd638bc00d807517be2f5c7d18991047a39f4734863f07be31541e083631e6e30840ee823505a208bc0e682ff20760d041fc82f303be3904721825900be094c5fb86b505da0412011d027184a008c61081dc80972fa45f68aa90016014c05b805d1f8a0fe47cd8f870bd63d2c6d28be317ca214c0188ea91b1e066403e8e2f003601d45ef8bd71f462644137808f0e2a386404a8c1b087608fc343827f0afa0a0c09c89d70516001c0279027184a008c61081dc8037019c0058be900a62fb47178be50632018c7a58da517c6214c0188ea91b1e066403e826f011e1c5470c809518362aa405b8f87087608fc343827f0afa0a0c09c805d1f8a275c1458e69175e001c2ae83ab0d56185c0ea863f07be31543d885eb1f360d8412f804b204e01343558007001618fc1ef8c550b26169408e8393091a05ac15482330122016c00d404d8b421bb4370813b184a008c0ee8c21009a107c045816f115a15b41b98b8516fe27440a9898c80bb001c30b863f07be01dc03480f30495014e0058bed000e1574355863f07be31545548beb01fe0d8412f80530116016c494844d089e114414c848f01ae141c0aa86c31389014e003800b0c7e0f7c62a8bed17c627ec2ad87f313ba1242018c03117da019c5f1895b17ca1ebc01b8be9006201745f54037930e23bc20281c3112628440d44031800e2fa45f68aa917c62f944298ea90d5615740298199016e39a43a6826300621aac3a6800b000e157419d863f07be097c1aa8bfb004e0362018ce7d041a00c419d8007038219ec01b87ab02ce063c0e3403180163d2c7c38d8f04de36945f18be510a6023c38a8e690f82306c21d823f07f23e6c2f585610e1231fc355874d00623f144eb828b000e157431f83df18aa187c04d90271f0e0fe42f58f4b1f363cdc3eb8bd71f462644612802303ba308456684f705e60a641d9811d0bda2a8c45383630a720baa04dc6ab0e9a062c19d8007009e15c439285c10636252a018c00700621bdc08840538016001c2ae818b0676070431f83df18aa187c5f580ff00a60d8412f8a9b0dda1b84045803700b6084449482430fe9022e00381770d5602e45fd4077800e1bdc035406797da2fa455c806700ee019c0cc8be700162fa419d8007038218fc30f83df111a18640c586ab0aba1eac160874d1252086c0e340778006022c067406797da001c5f38be91572187c5f28be30f62019c5f486ab17d6001c005863f07be31545f3861f01fe014c44683210036029c65840678006062c67e80cf008a) (ReplayFast.packedGroup 6 0x242c5f6404980922fb2070ca0917d903663ab8bec81af1c645f640d5870a2fb2068ca0f17d9033e1018bec819b2e045f640cb94222fb205ec8f117d902e64798bec816f23dc5f640af93f62fb204dcaa917d901ce5578bec80a32e145f6404395862fb200bc8f517d9003e5f2800f112a005c4e589ea802f27ec0078ab9112a17ac0578f4b00fa3cdc3e383c50546005c5aa8beb086e39fc2de802d1cd20cf4301807313aa0f742848c6f166a27844098fc5016e1a34024891f14d62fa47178647202a0adc7cd836101fe08744b982a10d2225343c88c471566010c0288af314521a12028c65f14420a1c5138fb118fe2cec34289a10f522bec57780ca80870e24021816b02420164028819b012602340b5836b18a901ce057802d001e2d545f58603157222543e383c5054602f42de809b154a01cc4e989d114f21abc5c3887507122fa406280b7129a25cc05c8bf880e72fac55c80bd166a01cc5f4864704b5026e55c802d067a026c32b866111ea279c099881317d2191c0ed8c550a29010e1d983a702ae10344cf80428197275c81390390451031612e8540801f003c5aa8bea81831eac30b802d02ce188c0c185bf006e039c0b540af801606fc00140678132019c0578bea8173057c62c40b792a222543e383c50b7a2d7c22e40b19362053a031c02d0061008e011873b17d5008e5f68baf00c611cc28c851b1572008a031c6f701c62fb42e889fb1572018a055c7d7016d02064e08bec80d301a405581cb01f22fb41968beb0dee038c19585670c6e11cc4fd86af01022fa2057c34b030a12fc356858080d32fa45f6806917d61cec0554069815602e405880af00d102e64fd8ab9015102c601980aa815f02ac2398bed157202a439d8bea815b02ac5f68459140e04c41c4877b0441011e0238bec8157002c0018be90156216422c8beb04da070419d86f7027902ae5f1803117d22f943d8800b0eee2fac3ce86f706762fb45038bad00062aa41f3863f04461b2c32f81b701da08c435781130a2e07ac1b485db01f609f4221409f97da2abc05440878156027c11c408184d2099c04c81d50a760a7466f87ab0936016c5dd404f940e013a03fc63f09b5013e00589fb08e6174201acb49009d00160028be8805f00b405e865f0d5e2342015cbe703160cec44580b100561eaa010c76101ca0e02002c005000e211444182591c863904129800500421f9c3e98be7005e20bc467808b000e0cf45f68ab919ae27ec2b382a307660a6401a89d5178e076c2238beb0c4e15542a2842d17ee169c35b84f3021900d62878b5717422f92010c08b000a001c3018beb0fa62f9c010840b005e390472188cf105e2fb45e38ab913f62ebc28781170fd20a8c50f8b5717ca202c01a845c80eb2dfc5f6402f80fe049c08a8bed00ea27ec0178005000e022c55c808103022fac301825d0fcd01fe5f6807513f6001400380e3067a021c0f980bd00fe146449a80a917d60d84340875b03a607fa03fc005000e00bc5f6808703e614bc0458075017a038c19e8e431c82094c12c808107ba09742a58c4b0fce1bbc371809309e2183c03f82f10ad1021e017800513a6021c4b78b35015a0014003802f17da1f4c5f3852f0c56022c03a80bd13f6038c19e8e431c82094c12c882f114202045ab82a307ba09743d38c4b0fce05ec0498551015e183a056c00517da021c03a80bd02de27ec00380e3067a146449a80a917d61a040ff408795722fb203ac005015a001a017cbed15722fb40028007067a1f4c5f380e300ea2fac5d78891112e0dcc72188a3112a390411b856d0cc21abc000826d0172022c0028007067a00bc0c1894b0fce081412e402f800a001c3e98be7005e021c3f38cc504b902f65f6826d04be14745d78bea8173085410f886e815b220c45080ca8143281c5f6409597da23bc04a841d0ec1017e04a8bea808f281c1d74011975e004201ace431c822a5c64d4011870a1972002c005002227ec5f6401197da001450388450015001644188a10022002c0018aa7000a22ac49086af0a4e011a002c01100062a9c491800b17c600144bf803517ca2a4416f893913a20602023c46b04d500d61ef863f033a1f4c5f388cd1c8639041248253110622845f58361006a100c19f87f5125223ac4cf821b0b061942008c00503aa0cf402f80050022011c55c8bec80bf2fac54d80170929011e02f863f01160cf400281d51c8202b41a9801717da2ebc330826d14120cc4535821f0ab20fbc0508046815b001403140a18132014a031cbed175e008a02fc00517562fb45d78ab900471984054860a80232fb455c89230cde24d2002c0050dee2fb44e5801100462eac19e8e411c861f4c5f388cf105e017c0508bed139600445d5833d00c603045f240a197d62ebc33780a10ace2fb2050c32f03d62f9454a851f05be1a343db81f3056e2e0411b405f97da272c422801080732fb432f865b04da00e2011c6f717da00144e580110dda1b847218e4104a6096423989fb0756008a008cbe306ee002a002c0a100be156437b8bed0c0a180430681d50fa62f9c466801117c6002c00189391572215c5d68b4916662cac5048be50f6204dc60887e7081605d400280ac815f076c176401181160cf402f86010c1a181c37686e11c863904129825911420264006853b182215140088bf70f56))) (q (q (ReplayFast.packedGroup 6 0x82c3e1802f0d1a14f401587b10f8a003c0198beb0212020465b80d5107a289c06b8031000600b419e8a170ad6185c306803700ca0d9a018cafb0a1d00be00580bb17d500ae0018be9000e0d4c19e802304162f943d887c3001600b45f580990d5602ec681830100b20d7c004402397ca1f143e1800b17d604241368080803f2fac3df8024802f005c008cbe500162fac08a80ed14560042009c013004600945f581128027000c0118013135a2fac05c80bd001620f435781d10055004e5f4800307ba00c42a5802f17d60dbc136800b067a042449a800d0dde26b432f86af008a007c04980130ef201da022c02317d60244022402f80062fac05c80bd004600940058109011a028c4d68be90cbe00bc3578be7006a0744022c00307ba0312011c00300462fa201ac003005a0cf4134808d115100c600186a70c4e02d200bc00b17d6042406a80808027000c016833d0069003e4ec800b17d609e409380108017000c05784730ba1001e0038be8801322a403c4007800e000c007881c800f2114001cbe500062f8c009800b152202843d88137000e043c564800917d6097c35586ed0dc21184088400397c6000c0058a9101421ec409b8007021e22d40228ac9006200245f5804715ce2b7412f86ab009e002c5f18017152202843d88007166629aa027c66b069e020c013401780261bdc0034013802e001c0048beb17d20d8412f801315360d3c5f1816d00062f9c5a483290016185c1d581770b4215d43e5804f0092040c548813712622ccc573866a80a3247c5f6400980120f7c003400980162a440508009137214a4276800b01e626e408f80a105f6000c5f181d7109a041406a86af01b216ba004cbe30f62002c050800301360bec003800912ea25f40eb884d01c202e4481807500a201240858069079e0b8c5f38b53161626dc10c400980162a445f187b10f3a196400580a1020201743578be917c61ec4005879d0bb6017c003863f03aa2a44050803100ae000c02e805100ea2f8c41b8be90f62002c3ce85db00be115400381d500121bb41b480f100260e445f383d30325015e02b805d0062025c3578be310721ec4005879d0bb6017c227800700c6000c02e89d9012e1abc5f188390f62002c3ce85db00be113c22889c50a020184264891280c7265c155806105d20bd426986e10a721a0a02bc29902f2015c04382330a06034c15482f905ee26c4058809d00d6018c1bc8bec80c7039406b828080bf001c5f4863f12510176001800b01420bec42640578166029411c404b908a002a021ca810559010679b8216807f1aa40f287c108720174047403b8c2e076a00acf9b00761f5c0a880150bd61b3a01dce6900ae02aa01cc025025204640d740178f8e005a01ac29905ea2b6a019c81d00050096422800680430cf4029401d88a631da00cc9d10176049408a80ee802f005c5f18845001e20745f44017802e000c0448be8802f005c00e80a100c6215c081826d004a0074074804313ce215c136885917d6018c4d680170032149c01080ad020e01fc5f4402187ba2f9c034800701320d2c0258020804b009403480330a56001a019c6af10b22fac49080a100d2001c04c80a717d204ac019829a804b0284074804313ce042c42c8beb135a09ec08180f717ce22544ad8b49020e1d240128be90c7e2d5c1b08bf9006a0524465814b03aa0c5c03840358cda12ec571816880432cdc4248b3e803b26b400b80ad17d200d45f3889507ba2d243ba801d18aa02b400b803517ce2fa400580990a5611ac4d680210196034453385970dfd0086054803917d60654169825f06c21d2a00ec00b0a5611ac00e802100bd00d65f4802d0a96002c4d68069069600cc01a889507ba2d2407f8cf712de274453389dd18aa01ca01acbe9001600b404c852b08d6152c4d680351132226c57c854d00ce02a45f5801d07ba037401c803b02fe006401f858d018e03f4061806e80730c840b580e7007100d6019834b00d2026429589ad07ba0974020803508a61f9201ac03513a627445338072806b2cdc3158035073e04b201ac035037606140b3832101ba022c5f54017802e2fa2039c0730132027c53c86ab17d603e4246839f09fd005e00b8007011303d44224017802e2f9c44a808917c6002c00183df01d2010c0238b4913ce032429e82928113005c5f380891089022e0848094802f033c00b80b713ce02fc067826d01162f0a05fc00b017e2f9207ac10d1039033e5f480cf103a003c42240cf90ae002a056c9cb015a002c3ed8845015e003c07a8be700d222945f240ad9396033c056812117ce003c42241219396033c05680690fb603d2056c007000602b44c98be6823f000c4ec82fb1376213201dc34b048a00ea085c15d02be042a03bc02d00ed044e4d98bec81df04242b64037806e000a010c09900422fb205dc10901750246003809117d902d637180b480a700b40294043808603ba088c02d0d35043e1ef800680ab00b4301404d809a015202dc05b13f900b60168030801f003c5f6410d801e2fb2033c06717d9013e0278bec802300445f640bb81762fb2084cbaf17d9041614f8bec8203159c5f640ff93c22fb205fc0bf17d903ee2ff8bec81f30db45f640f782022fb207ac9eb17d903ce0988bec81e329545f640ed902e2fb2075cca917d9039e3b08bec81cb) (ReplayFast.packedGroup 4 0xeac013858d0b722b842d3811c800326b4001800100262f94012800f001626047a5807d005a2fa400f881d1e6e40540038ea91f8a3694734800517d6042473e883d0032287c0668a6b0d1a0144024850f152e0a1c5108d911f363ec401f8c7f1836268402087a916a6275c7178843044a0b84358801b00290006007801317ca002c4c0800f00262f9401180490096000c1ef8be90c7e002c0078013004629ac2ac801d0a76185c0ed8021001a00b419e8beb00a2002401180030742000430b8be9103a0f7c31f800f00262f940058a6b0d1a14ec34580111262267c0f881b3002d002624d807b0f5602341ab80090d5e26b441e402380162fac59780188043000c04c80210005003e0018be900260d4c19e802317ca1ec43e287c3001600b45f5811707da1674000883d0d5e211450b800f0056275452d8ad1007201fc02d803b018200d40b5402b80062fa4009800706a60cf40118be50f8a002c5f587c300560fb40168845001e3aa47348e7d1b4a1ec46c8803f18361aa4026827f1e6e1cdc2ce883d0d5e285c0008117204e3f1434682871442289c7d880eb01f63d2c7cd85eb005e000c5f4800d108a01fc0218035018100be0368e2f003500ae5f287c50f86002c5f5802b0d5e32dc41e402b8006004c5f2800b17d2001c1a9833d0046)) (q (ReplayFast.packedGroup 2 0x2c31d808510fa0e8c0e98751160a2f9c08d86ab015e00145f28815167212a4315803d0641002e00180af000a036c014800b09360a641b585368017000c002835301c629aa004c0010006001c19e809900a6097c19780df01b6126c31183a30b9100160018001005a02644ea825f067a14ec35585d707d6) (ReplayFast.packedGroup 1 0x22fa41b080090002000c5f4800706c200b40128055067a0264029825f07d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008800800100000004000000000000004002000a0a0000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008800800100000004000000000000004002000a0a0000820000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800800100000004000000000000004002000a0a0000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 77, 79, 85, 87, 101, 114, 174, 204, 219, 231, 235, 250] 0x40008800800100000004000000000000004002000a0a0000820000040000000 hsat ?_ (by rfl)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
