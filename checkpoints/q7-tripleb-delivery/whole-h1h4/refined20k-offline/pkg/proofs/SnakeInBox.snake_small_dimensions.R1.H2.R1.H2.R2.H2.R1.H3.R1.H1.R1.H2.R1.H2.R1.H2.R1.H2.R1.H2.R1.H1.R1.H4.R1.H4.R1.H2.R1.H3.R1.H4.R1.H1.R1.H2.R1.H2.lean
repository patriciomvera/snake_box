import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232463889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x115195) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023c470881)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x19226444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1e634c59873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3746684d)) (.fork (leaf 0xf21dc39867) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762bc558a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235464859)) (.fork (leaf 0x1762744d893) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722d454839) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e635469893)) (.fork (leaf 0x14224447889) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x101153) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762d459893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1c22844f89d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1a632c61883) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da334658c5)) (.fork (leaf 0xf21d439855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c64869)) (.fork (leaf 0x1622a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x111197) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45b8b5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234467891)) (.fork (leaf 0x19a2744888d) (leaf 0x12589a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc56831) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1be27c4d81f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3446784f)) (.fork (leaf 0x1021f42e83d) (leaf 0x121892))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2744d895) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xea1941a825)) (.fork (leaf 0x1f62ec5589b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3646a855)) (.fork (leaf 0x1a625c49883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722d4598a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea394628a5)) (.fork (leaf 0x1c629451883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1b235c6a8d3)) (leaf 0x1181c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be35c69897)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x5b036)) (.fork (leaf 0x1ee2dc53837) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c2344678cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124818))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x17e2844f897) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xee1cc33863)) (.fork (leaf 0x1822fc5d8af) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc33837) (leaf 0x120810))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x17627c4d88b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd219431845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e635c69893)) (.fork (leaf 0x1a22c448889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762dc59833) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744c821) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ca31461845) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba344668c5)) (.fork (leaf 0xf21d432855) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1722844c889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x19e27c4888f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ce394718c3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14227c4e89b)) (.fork (leaf 0x2023045e8a1) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de33c6584f)) (.fork (leaf 0x14624c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17e2c45788f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ba2f45089d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822f45d8b5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea35462855)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722d44a835) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x16a2b4528a3) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xb0d5a2b2)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b234464889)) (.fork (leaf 0x1e61d439853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be3646b897)) (.fork (leaf 0x1ae27c4c897) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x85)) (.fork (leaf 0x16e2cc53837) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x13623c45883) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x106605408))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xd219c32863)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1dc39837) (leaf 0xc758723e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c678af)) (.fork (leaf 0x1da2b45582d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2f45d89b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635c69893)) (.fork (leaf 0x16224446889) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62d459893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1822844f891) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1aa324628c3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3346588d)) (.fork (leaf 0xea1cc32855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x1722a452889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1b22644b889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc5a839) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c234466891)) (.fork (leaf 0x19a2b44680d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c457891) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846f8a1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2dc5783f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19e32c6384f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xde1ac1782b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3646a895)) (.fork (leaf 0x16a2644a893) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ea2d459835) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c718c7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x73066)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344678c9)) (.fork (leaf 0x15a2744688b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc568a9) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be35c6785f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021e43b839) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba35469855)) (.fork (leaf 0x16625449883) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x112a23)) (.fork (leaf 0x1e62ec59893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d239462865)) (.fork (leaf 0x1822844e821) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ca354648c5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1942a835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3945686d)) (.fork (leaf 0x15e2b45588b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0x13e2744d893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b839) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b6354698c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1161f5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718c3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x18e31461883) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e31c4784f)) (.fork (leaf 0x13224444809) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1de2c45782f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ba2f44e895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x20230440841)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1aa2d44e895) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2944a835) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c63867)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1378be))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xb2d5e2ba)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b232462889)) (.fork (leaf 0x1e61d439863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1171a5) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c69897)) (.fork (leaf 0x1ae2644b893) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x20238460881)) (.fork (leaf 0x16e2cc53897) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x11e23445883) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e29c4782f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822f45689d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3344684d)) (.fork (leaf 0xf21dc33837) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762bc5582b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b23544c859)) (.fork (leaf 0x1762744d88b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13a2540e815)) (.fork (leaf 0x1722d44c839) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1a224447889) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762d459833) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea394718a5)) (.fork (leaf 0x1822844f899) (leaf 0x110619430))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1d439865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1d22a453889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1422644b889) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a899) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c48851)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x116a2b)) (.fork (leaf 0x13e25c4781f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1de33c5788f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de33c658c7)) (.fork (leaf 0x1021fc3b83f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63d479873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13a26c4681d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xee19c1b827)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea39452865)) (.fork (leaf 0x16629c51883) (leaf 0x115623444))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e3346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ae27c4b817) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66891)) (.fork (leaf 0x15a2444688b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x2023e440879)) (.fork (leaf 0x1822fc5b8af) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be344678cb)) (.fork (leaf 0x1021e43b875) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4768e9)) (.fork (leaf 0x17a2b44682d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e636c698c3)) (.fork (leaf 0x12e25449883) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e62dc59893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1c22844e891) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1da394668c5)) (.fork (leaf 0x1ca334648c5) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a23346288d)) (.fork (leaf 0xfa1d432835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b899)) (.fork (leaf 0x1b22e44c889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x15e27c4788b) (leaf 0x12681c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e22c456891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x202304588a1) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be33c6384f)) (.fork (leaf 0x18628c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17e2c45782f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1722d41c835)) (.fork (leaf 0x1822f45d89d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1aa2744c895) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17a2d452895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce38c63867)) (.fork (leaf 0x15a29451825) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xb1d5c2b6)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d236464889)) (.fork (leaf 0x1e61cc31853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c63897)) (.fork (leaf 0x16e27c4b893) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x87)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19623c45883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14227c4d897) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63746d85b)) (.fork (leaf 0x17627c4d893) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2ec598ab) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x16228448889) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762dc59893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ca38c52865)) (.fork (leaf 0x1822844e899) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ca334628c3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3346584d)) (.fork (leaf 0x1ea1d439865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722c454889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646b899)) (.fork (leaf 0x1722644a889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45b899) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233448851)) (.fork (leaf 0x19e2444788b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622bc48831) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1be35c4f897)) (.fork (leaf 0x118a2f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be33c6588f)) (.fork (leaf 0x14622c41803) (leaf 0x122814))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63dc79873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1422744a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3746a855)) (.fork (leaf 0x16a2744a893) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c71867)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1ea3cc728e3)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(conC h 11 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x10d197) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x79072)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c234467891)) (.fork (leaf 0x19a2b44688b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3d479875)) (.fork (leaf 0x1622bc56891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1be27c4d88f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2ec5b83f) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be3446788f)) (.fork (leaf 0x102a03) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ba2844e89b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xda19416825)) (.fork (leaf 0x1f62ec598ab) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x13625c49883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e4748d9)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14e29451883) (leaf 0x114621440))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1ee39c6b8c7)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [93, 91, 31] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3346284d)) (.fork (leaf 0x1ea1d432835) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3345686d)) (.fork (leaf 0x1762b4558a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646a899)) (.fork (leaf 0x17627c4e89b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822e45a899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x19e2bc4780f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x14227c4e891) (leaf 0x134838))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1a631461883) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de37c6784f)) (.fork (leaf 0x19224444809) (leaf 0x123816))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e638c69873)) (.fork (leaf 0x17e2bc5588f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x131832))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xea1942a845)) (.fork (leaf 0x17a2ec5689d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023e470881)) (.fork (leaf 0x1722dc53897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x11a804)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a232462889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10f1a5) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c698c7)) (.fork (leaf 0x16e2644b893) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2023c460881)) (.fork (leaf 0x17e2dc59837) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1922a444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2bc5382f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746689d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xba16c2a853)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xf21dc39837) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646a899)) (.fork (leaf 0x1b62744d893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45a899) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e635469853)) (.fork (leaf 0x16224447889) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da39471865)) (.fork (leaf 0x14227c4e821) (leaf 0x110619268))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1622bc568ab)) (.fork (leaf 0x1c632c61883) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21d439835) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1722a453889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13225c4a889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234467851)) (.fork (leaf 0x19a2b44888d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1121df)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2ec5783f) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c4784f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13a26c4a81d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda19422825) (leaf 0x7e0dc17827)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1a62cc49883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea39462865)) (.fork (leaf 0x15629c51883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1ba36c6a8d3)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b633c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239c72869)) (.fork (leaf 0x16e2bc538a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344678cd)) (.fork (leaf 0x13a2444688b) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1be2844f897) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x2023c440871)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x120890))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4778e9)) (.fork (leaf 0x1da2c45682d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1b627c4d88b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd219431825) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635c69853)) (.fork (leaf 0x340580a012223846010) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1822844e891) (leaf 0x13583a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1aa334648c5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da344668c5)) (.fork (leaf 0xf21d432835) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c64859)) (.fork (leaf 0x1b22844c889) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12222408809)) (.fork (leaf 0x1722dc54839) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c456891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ce394718a3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x2023045c8b1) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e32c4784f)) (.fork (leaf 0x18624c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1de2fc588af) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x17a2844e81d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822f45d8ad) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa3144a855)) (.fork (leaf 0x16a2744c895) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ea2e45a835) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xb155b2b4)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d234464889)) (.fork (leaf 0x1e61dc39853) (leaf 0x11b806))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15623c45883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xda1ac32863)) (.fork (leaf 0x1fa2f45689d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1cc33837) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1762744d81b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1a224446889) (leaf 0x12789e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762dc598a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ca38c62865)) (.fork (leaf 0x1c22844f891) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1aa334628c3) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xea1cc32835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239454869)) (.fork (leaf 0x1d22a452889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1422644a889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e234466891)) (.fork (leaf 0x15e2444788b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e22c457891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023846c8a1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1ea3545a895)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de37c678cb)) (.fork (leaf 0x12622c41803) (leaf 0xcf597242))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1622bc5388f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x17a2844e895) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1622b41882d)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3646a855)) (.fork (leaf 0x1aa2644a893) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x110a1f)) (.fork (leaf 0x1722d452895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1d239c728e3)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e2bc53827) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c64851)) (.fork (leaf 0x19a2744688b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1be27c4d897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c6388f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1422744d895) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x7a0d416825)) (.fork (leaf 0x1762cc5589b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1a625449883) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1d239452865)) (.fork (leaf 0x1c22844e821) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1de39c678c7)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da374668c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e2b45582b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13e2744d88b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2d459893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x14227c4e899) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1da394568a5)) (.fork (leaf 0x19631461883) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de37c6788f)) (.fork (leaf 0x15224444809) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c698b3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17a2744a81d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xda19426845)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1aa2744a815) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023f470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xb355f2bc)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 0 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0xea1cc29833) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x16e27c4c897) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x5)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x13623445883) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1de2fc5788f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x20238440861)) (.fork (leaf 0x17a2d45689d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2f4568ab) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be3746d85b)) (.fork (leaf 0x1b62744d88b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xea1541a815)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x14224446889) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea39471865)) (.fork (leaf 0x1c22844f899) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x17e2ec578ab)) (.fork (leaf 0x19a324628c3) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1d439835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1622a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1722644b889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233464851)) (.fork (leaf 0x15a2744680d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622bc54831) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8d9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133836))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc5789f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021fc2f83f) (leaf 0xce595242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc558a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x17a2744d81d) (leaf 0x130830))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xda1ac1682b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235462855)) (.fork (leaf 0x13a2644a893) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1c62ac51883) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1be36c6b8d3)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xba56d236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x6b056)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c66851)) (.fork (leaf 0x19a2444688b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1be2844f81f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de344678cb)) (.fork (leaf 0x1021e43b869) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4748b1)) (.fork (leaf 0x1da2f45682d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1b62ec4d893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1422741081d)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e636c69893)) (.fork (leaf 0x13625449883) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec598a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227448821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x19a32462845) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 98 [100, 102, 34] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1d42a835) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc568ab) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23646b859)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x15222414809)) (.fork (leaf 0x1722dc4c839) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae35469853)) (.fork (leaf 0x19e27c4788b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de33c6384f)) (.fork (leaf 0x10ea1b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622bc4782f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23746a89d)) (.fork (leaf 0x13a2544681d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ea2d452895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xb255d2b8)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61cc31833) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ae27c4b893) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x4f01e)) (.fork (leaf 0x16e29c4b837) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0x19626c45883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14227c4b88f) (leaf 0x107607262))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xde1ac33863)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2c45688d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1b627c4d893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ae34c61853)) (.fork (leaf 0x1a228448889) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1c22844e899) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca354628c3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [107, 97, 41] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d22c454889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646b859)) (.fork (leaf 0x1b22644a889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b839) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e639c728e3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2023045e8b9) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be33c6584f)) (.fork (leaf 0x18622c41803) (leaf 0x122894))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1622bc5382f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1422744681d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x720dc1a833)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea35462895)) (.fork (leaf 0x1aa2744a893) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722d452835) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c71867)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1ee3cc738e3)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21d439865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1f23a473869)) (.fork (leaf 0x15229c52889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x110197) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234467851)) (.fork (leaf 0x15a2744888d) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e26c4781f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2ec5789f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3446784f)) (.fork (leaf 0x1021f43685d) (leaf 0x121812))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1422744d81d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x15a29416825)) (.fork (leaf 0x1f62ec5989b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0x16625c49883) (leaf 0x128820))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f1b3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3b472865)) (.fork (leaf 0x16629451883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1a233c668cb)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19a3144684d)) (.fork (leaf 0x1ea1d42a835) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762b45588b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x12223c46889) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762d4598a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1181e3)) (.fork (leaf 0x1822844f89d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1de39c578a7)) (.fork (leaf 0x19631c61883) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be33c4784f)) (.fork (leaf 0x15226444809) (leaf 0x123896))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1e638c59873)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ba3546685d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xde19c27847)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10e195) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2023e460881)) (.fork (leaf 0x1722dc53837) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xb4561234)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22c445a8262881f2c440f88b6503d910261ac82b785620ab412f429d856e0ad412f429b85360a7413244059f923f62194c3291c3d100e1948e1c87ff0ca470d43fd865238621fdc3291c2d0a5e14b8d3087f30a5c69743f5852e34b21f8c2971a550fa614b8d2885970b2c69143e3859634821efc2cb1a3d0f661658d1c876b0b2c68d42d185a234021d9c2d119fd0ebe1688cfc87470b4467d43a185a233e21cfc00b19e10e761788c9a87370bc464c439985e2325a1cbc2f119290e3e0988c7485d70bac632438b85d6318a176c2ed18ad0bf61768c548553311c17e82a918710e1617e8c3486f72c243ef4365961218021afcb0d0a350d7658484fc84d72c2c135435b958e1fd44fe435986120bda1a9c695174a1a4a1a5c60f0d250cde34c85f90cc10cbe3ea8a0f101d0cb60708b0e86571fe458b43299c26000470a43198cc22e6c32f42f398da31bc03f42ef8a2a2c5a168ccf504ea33da165cd171a32187215fcd0316be3412150cd330c7634d214bcd2504f2349a147c54b16250a366708cdf16ae32d2068ccc90196332a005c00b19b63324665813700160b041788cdb01a2322c64d8cad00160bc40988cdb01a233746608cc3196a32a464c8319190d04de64f8b55194103466658cc918fa2d2c63f400b865203441788c9d0582323c1778c7b05d631ac09b828f052e0a8415f828d00163f5c7ea8bfa8017002c604428d851a305a15fc2cb18410a8615f8c2e852f0a8461f428f851e313a09bc2d118b9034617882c102620bac1768cb11966327c6508c9b1916323463e8c7f18ee319462b80d105520a5c61b8c391866309c09b8c2481a3311c6208c4301a20bca194c2f1058204c46628cc7196a0c546568c9b191a0c6663a8c6d168a31ba18accb5193e2d4465042fd85fa308c1388c2485fb0a5c61342f38b322c3a178cc9104ee324a160c13105de31e2098c2f105e60b0415482971892312c6218c37187230cc613813118490bce1768c5885e30bac63342ef85de0bb41688c5a85df0bac63442ed98a2000c62942eb98be09cc63042d1851e0b04626428f85420a3c61e42a1857e0a8461642bf85960afc60f42cb85960b447ea8fd317f10b460058c0685970a3460a42c1851e0aa461d428f85420a3c61542a1857e0a8460e42bf857e0b047e98fd117ed0b060058c04857f0a3460942a9851e0a5c614428f85420a3c60d42a185420aa47e88fcf17e90aa60058c0285430a346084297851e306414b82a11f9a3f2c5f842a180162ffa14bc28d18190a3e14782971f9e3f345f9429780163002147cc0f051b2c2c605400b960e2ff2004c0091732002a143c009172e002a141c009172a002a13ec0091726002a13dc009170e002a003c00916f2002a002c0051672001a13cc005166e001a13bc005166a001a001c0051666001a000c0011662000a13ac001165e000a139c001165a000a138c0011656000a137cb0d16122c92132cb0b160e2c8a131cb09161a2c8212fcb0716162c7a12ec00b160a002212dc00b16060022125c00b16020022123c00b15fe0022121c00b15fa0022120c00b15f6002211fc00b15f2002211ecadd001508ee529800a846f26ac00542359352002a119c80d000d08c64058006845320240034225900e001a10fc805000d08664018006841f200400342098ffe001a101c7fd000d07fe3fd800683fb1f0c00141ef8f7e000a0f5c7bd000507963dd800283c71ed400541e18f5e002a0efc631000d0776317800683b718b400341d78c56001a0eac629000d074e3138006839b189400341cb8c46001a0e4c621000d071e30f8006836f178c00141b58bc2000a0d9c5df000506c62ee8002835f14d400341998a66001a0c9c531000d06462978006830f14b400341858a56001a0c0c529000d05fe293800682fb1494003417b8a46001a0bbc4e1000505ce26e800282e3136c001416f89aa000a0b5c4d1000d057e267800682bb13340034157898e001a0a0c4c5000d04fe2618006827b1304003413b897e001a09cc48b000504de243800282631214001412d800e120c002412b800e12040024127800e11fc0024125800e11f4002411d800e11ec0024113800e11e40024111800611d4000410f800611cc000410b800611c40004109800611bc0004107800611b40004105800611ac000410388ce002207dc45f001103a622c800881b7115c00440d588aa0022066c32d001103161958008818709f400240c184f2001205fc277000902f613a8004817709cc00240b784e2001205ac26f000902ce12180008163090400040ad847e000204cc23d0001025e11d8000812b08dc0044093846a0022048c2330011023e0a08004811b04f4002408b82760012044c1390009021e085800080fb0424000406f820a0002036c099000901ae04b800480d30254002406781260012032c08f0009018e045800480c3021c002405f80de000202ec06d0001016e035800080b301a4000405780ca000202ac0610009011e02e80048087016c002402d80b20012015c02d000100a60158000804f00a40004025804e0002011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xbbc58846218abe13d431040e1961e2d24070462993261822313ca8717a22a32312c4fb1625188e4cb8b168c4313bc24087d304c617ac13744fb89c61df431b81d309f6182617c8b8305e913f63048b1289d313f458d42ef8c3213a2042c08505de2c3a30fceab1d81186e78b827b1e31179e7d185e68c130094018803701ae132417a82f91705181e5c284188c071c745884601867210522cfc59f038e280a2fec7e904dd17be0ff85cb1405154e2a98fac8bcf154c7d545e5941a282c59445e3933a2c5a237c6350c2a11ba2f0c3330acd177e214841a8bbb106c5b884128b8f171c2d945cb844a08c442345c98efa14f42c141ff83fe080c42345c7974216d22e2cac90c2227f22d4c331077916965728ac10f4a2bda0e9c65d03a6196a2d0c9ff17de280a2b1c1910ac515ee0ed81d50cb1158e2bd826e8a432c4458b85210da611c206ccac70ac5035e06c80d68a6314c458840d9962e267406c82ef0a6a2c4a29cc53909c9167e0ee81d70cb116764c2897105ed166e264851f130a0bda2ccc4d10a3e2c4a26fc5151225035e0198035006e009c0128003161e021426f80d71636163e58e84d11626132e58e84fd0efa18dc270865d03a62c5c4cc855f099e132a2bdc4cf0452211a27dc5491026160c425818508a905c658b84e702e209bc3f3891a89972c7458b87f5067214ba241c6bf0bd106ce217841681af137c58780d7010a2c6c01b8035004a00c458e803309a2009c27e800304e2120c1a28b13162e26643be863709b216042bf84e10cba15040e9821f0a5e1f9c3f684fb04c606cc2b38b110f2e1c72241c02509a2009c27e8b13162e1fd44cc8033006a00c401b800304e21df431b84d90906132c2bf865d1622074c569821f1229159e58e844b098114be58e8b171236245415e844508262dc420d450795a614ba26fc033004e009401b8b0f010a00d413884df16362c5c4cc84dd000613542b385771625137e5878085163600c401b8033162613243be800d162e122c4cc8027004a000c13886370a0e137c26a84e10cba074c2424579962e2b1c2328473032209ba16dc2d916fa0b6a2bbcb171332137426a855f00061df431b84e10cba074c26784c30fe9133e0c884ce8acf2c5c4cc8579064a2c4c4b886370ace19722bac6370f22140e34d869289bb2c5c26f87f5158e137428145718d361a7c594456d84fa15b22b7cf51075a3d4a2b6c3cb074a0f94200456b8ce219f432e443b9f2e10ec7cc456991162e9444445678d3e1a6c58b8979130a260c17b84db056614b448c893516522b943d08565949e2bda2b1c7f51225157e4248bdf108d157649a8b288aa73e9c1418fa88a9718644fe45298a522c3a290cb11162e14545658520838f071c0e486588a6f184c28a4535961e12ec29345338db21b5c1314531959214be30c87128a2b234428a452d962e1a7c34c84db08e609ba295c76717a21db2294c5ad176216ba293cb0f0f3e14f42d64525835e09ba291c6d50da6098a290c71312261b5436987ed04c5147e3be853d0b01146e2a185808a3306cc0d8871c8a07140c58b44d993321df42c08321095b12b40d886370a82136432e44d192e2134228bc1b10cb5145646682628a0f2c5c4cc8271001a122c281c615158e1fd413188cd12251366336866b09b2098a27eca3d06720efa27dc19303aa09ba27bc68b17861a32275c89111262ca2274cb111592292438986d50da6115c13187ef13f90cae2c08bb10afd09ae135832a89c726144b882f88333066413744e18cb62f0c32c44df962e29243fa8ac7097e13764688912891b1234588421f83321154137821f108d136e55e8ac31651136640887ed1101135e1b78b7d06e1135651e847d171e0efa260cb1d033e1302268c985055e0bda267c21f04dd130e58b891b17d22452242cb1714921fd45638457090a282448a857f0332123e119826e890b2c5c3fa8484890700c401b8033004a008c016877d09060c841938b1704e2132c2478b170fea13243be84850b0215fc2a08a49162e12fc58e87f50c6e197434c8489099e204413181b513fa067c56a84c2899f2c7458b87f5111611540cc8465122a0af456a819f082513364418bdf1101132e01986370efa00dc32d848f947a123a264c77d08fd11f651e847c898f2eec262c5f304c620443e6884889872c7424484c18856106225fc45706b512b632d86670cb112ae3cf8766892f2c443678ac90e25125646a826289271b3c58e448f9492009c58d8489077d02160428b110a2e2c5a246c6cf08e1122e46885410db21392244c339067e121e1ad8b1c890b261422982f6890711fc19682f90a7a26142c0448190221f2c424447f92e215242c0447d86620f0a23dc26f08aa1f9c444447986d60dcc04683a904c911d6251869d0cc511ce4898209123111c65888acb0e2511be13a86c70be217a2094cb11025207c2236c6af0d6610fa235c6150d15119e58b87f11225119648d8bdd1231118658b8ac71166244a22dc45b0f6d117e31a843088b71cf439d845488b322145ed888888af26e44dd826288ab2254447826e88a72c5c15982af122611365638b1c888f261c4c78b28888b113c56b8b10887f248c21f444185720aec12f443f924e09ba218c615137617a2216c695177e1a3a213c0eb01da0992212cb750df5108e5638b168823) (ReplayFast.packedGroup 6 0x7b404484cb83ee0992262c5d30baa2ca224aca11141a282c507826f0b9a173c59442379ea2284c7a941e383c608dc594448b837a2d040e043d787ae2c6a23bc3bf16350d7e19f83be85df17642ed8b28845b13bc2c041eb8d6a1acc59441d591ae125206bcb130c7a1b5c3b240c5902e098a01acb130efa00d2021c77d0ec900de49c893304dd00d658986370a7a1e7c295403388720b52018c735165100b63f485a1004f285450d8b28804b14545414023806600d4018802d006e009c011802501ae010c02380c5163a13a42cc84fb1625040e48b8b1681cf115442540e59ada360a066cdbd03f636fa062c031006e0094011802d01ae010c023803509c6009c019851f0656031426a84fb162503160128023005a035c0218047000609c4311848a812324745d68916808f0394587404381ae00cc01a8031005a011c02180370006009c011802504e2075458e84e905de02440e98637162502461af809116222c5c2898b1d0b32163c58d409186be2c7417784d1161e039c5888b1d09d2138423b81eb09d2158c58b84e1045a266431080930abe01fc0818263098a17c42fa8b1b066615b4214825906da0dac1d383d101222c9c06280cd05a511de58e84e9162215fc23b8581162e1ea410f822d133213640c3817d0996098c2a08b1289b32c74274855f162e09bc3f387d50fae0ccc21483bd0a5e0abc288841b04c60ddc3174171962618dc3b6409382de05c2048c091012606e20f5c563162e157c4cc87c703d605ec13744cb8a322c4223bcb170abe087c4cc853686bf2c5c4cc835f0976166c14a83bc86bf2c7426882ef16260d7c58e83330acd0d7e5878b1d09d2157c270822d09b201fc3108b1b099605ec0b7835f04de14743e3847704c613fc2f8835c89b3292458b87f51332087c2af84e1163a16042bf84d90a8214dc13181b50bde27f40cf842b04de113c20b817d057a1192314cb1b068a0fb426e45df949a0ef2260c3390981166e3fa8a49099914de3e3862b03d5148619985de895b2c6c1a2848d87de137222fc91d175e246a0f5cb170fda07ac48d422d962e2b4c4cc855f0fea08b410f89150a16144413782630b96185c4ff8a4b0779087e2b1821f0afd08b658b87c703d609bc285891283ab14841168b11162e07543d38513091907561168b1103aa1b3c58941d5845a2c442908b17159600940138037006600b401180d7161e039c3d4848d0a22075426a81c70efa2c4a0eacb1115961834013827108ae075429187f10a6e27f20eacb1115961834138800f0e3607540ef845f095914de52683bc895b12b43f88262891b2c44306848d16251486116853704e2000c2f18b110f4e2c5c28985208a6f08b458880d7005a000c0138023004a09c458780e70f52166c51e84d516360efc1e0833f149a18645648a0513fa083c1378b170a1614dc238459b845a00cc013802d004a008c01b80d704e2000c01a8b0f01ce166c3be8b128b372c4458b87a913321484285845504de1f9c190856910221444131863509c2197434d869f16262c4458b87a91332148428886370d9e142c13787e708aa2b2c2b4881104c6184c0da83bd14a22c5c13787e70ed62b842cd88d30b3a172c504459b962e09bc3f3891d125618b229bc7f10a45061e0c981870afd148658b8b110b3614dc29043b7876e2c9a2d4ca0117b6281228bc1b70a2d166e5888b17159611cc48c891304de1fb40d785230e31071e58881c70af61c6a2bbc63d0be617a21decb1b077a2e2c1e0456596360fb42d4456192622ca226ec3bd163512b65638457140112167c0827d1f0508b601280270066147c06b8035005a011c0218037004609c42428003045a2c4c25684d50ac912b631b81d30aca2c6c58b84ad14a216a2116c003161e039c1168b130206088c31b852b0a82156c2b08b1b064e0c7431484d50aee074c32e855f02f6158c13784550d361a7c3e389ad0a660cc42b6876b077e2b8457283d109b912162428b128a3f1df458944ad8976178c3cf853d0a3e12b22b2c5e30915147e0bd81850b7113765948283164d12b6198826f0fce133414a83bc89172c5c26e850f0c5112160198031006e000c013802504e200343be8637090a178c28f859b0f3e14f44bc89830b122c5c2df85bb0566122c31484d503a61974137869f0fce136c48e8931165200245728564890b00c401b80350066009c01680250046035c0018271161e039c1908327045a18dc3be852b0a8218a426a854108ae2c5c56387f51492132431b877d03a612b42428a09091e2474469859d0afe172c315462f8bea0db2316cb1709b609bc22a87e71116247440889310a662ca4572876a89ab135458d462b82fa09ba314cb1709ba29243fa8ac708ae12fc50386150c1e145448e848f8302123a312c3390835165e7a88f531442288c13744df962e1fd456384de8917143c2454535961e089c07344fd81ce2c3a177c77d1625035e27e8033004e00b40128023006200dc04280d7006a09c417784fd01ae00cc01a80370062009c012862509d20094011802d01ae03840138035006609c4018803709fa189458d84d509c62c4c58e80850b9214d4042859709b914d6314853485df2c4431684e916362c7426a862b05dd18b627d8b128c571e9c3d4832c8c43157c27a84ef09021f4c310826f04c61a6431a865e85df))) (q (q (ReplayFast.packedGroup 6 0xa8469b4679999a199e6518cb685e730cc179440598620bca1cec405073a199c7df439d873a3f1a202c4050cf2199c7de4679873a3f12242c4851efe19e47ba4485890a3e2234ac6951efa19e47b94695890a3e1a328c6511ef619e47b84651890a3e12201c4030bc63c52201c61b1e410ffe1ff85e31e250ffe30d8f1e87fb0ff42f18f0e87fb186c78d43f587ea0ff432b8e3e87fb19f472643f59c9e39621f8c3f107ea195c71e43f58cfa392a1f8ce4f1cad0f7e1ef83f10cae38ea1f8c67d1c910f7e7278e5487b30f641ef86571c710f7e33e8e4687b3393c729432986520f643528e0287b31a3470843a388060e8c3528e0087471a34707439787fe0e5c3528dfe872f1a34706438b87fa0e2c3528dfc87171a347054385870a0fd40518d0d07bd0e161508d3a85fb0bf41f883d90746342217ec2a11a710bce1cb865105e60e2c17e83850d291b1e7bb8a4b1ef118ce4db85f70d8e17a2318c999162d116e003845a889f113c2c7408981122c42297c273010614ba086c275029e04bc086462d8fd218b2312c00110361fbc3e244fb8d3218c2038c27300e601c2238cb130f3e11c2193c625064e13ea312c94705f514de34e863283872c4c5748470823707d408d85370385169658e84290c491666139852e898b166458e449594162834262849484f709ec49e89ac845b1504116448986621222004c0090b490cbe002832e886309d4218472f8b062ea42c4441988322c72070c0e1008d11ce2398b1688df26ec237452b8a562c4a04dc27701351ca620c8b1c8827104c58e441b88362c7238dc71b16211c5e38b8b108e331c6458847158e2a2c4238ec0070f6d1c4e00087c48e1b0a0c56f4463800a203a143c28708c51c2e3b48b128e131d945894707922a2c5a382c91d162d0916000824489a7000c269470384f626b237fc27502191bee1398070880309c4017414384f2050a13ec27d08010efe1df8b1a87870f0c58d43c187822c6a2f4c2750bd107a60f48b108473001c11c46f7878e2c6a37ac28715e11bce48c8b168de3244c58b46ef950e2c72376ca8b16391bae0048af68dd32a0c58e46e78ed62c4a372ca8d16391ad65448b1c8b6f2a1458e40df81be2c3a06ec0dd161d105620a8b1c8b6716cc587446588ca2c5a272c27309c916d62db8b0e8b5b16b458745b18b6a2c3a2d7c5af161d11a63b68b12875f16c458743998ece2c4a176c763162504de004846881470ebc0518ce9051a337c6708ceb0b86332c6678cb905da327c1478ca081471ad41cc8ccb199204dc1cc8cc90d6a028c1768cbb19460e5c32882f307160bf434a838518622cec6194137996a32e409b82ec8147327c0518ca08dc73b6c01b8edc8dc32c4c3b28bc70ed1035e589877d01ad1b7e58e8ac90d9e188a36ec0ab0152097a36dcb170fea11822e4c4a50b911b566b386a11ad11b1619e825e81c7038c587449184e2205425c849086971a641a5442d885a0aac34e826e878b0f1458d46958d2a31121ccc39919a510ee21d8f9c8d7b10ec7cd46b587323352179c2f318e119463288c80853f3a0c14f8e848d6736f43948dbe8d573b6c4948edc8d4f001413246a59bf20b046fb468b9b9637346de8dbf1b622ddc6d4462f9d06225c74245dd8e262c422c6c2f5169e0bfa2adc79f0ec511c62aa8762873f110420e439b88aa18bc137438f84ae10e41b54323924a2484594431586060c6c17f42f19622144c23842d187ee05241e442cb893a2122160c7a316250afe1908323161e0a9628985ac852f177458e41318c321a2a068c2710921032674182a51d09002e15f86a5052e0b2c1758d1505a20e6c1c7800b02620b041788cf119be33cc64f831501923284670855b18dd032663a8c8d01a2328464f8ce119be31f463f80c90b1a2c3a068cc9b190e32646578cc101a2335a1c7c38f19520e7c1468cbc87370e7c146839b198233640058cf28d4b0a8469f42bf9aa6354435282bf1a811a961758d1107c60fe41d9c2a11a790bae1d986a507323364175839b19851a96677839919a633246658ced19c22d6466f439985d632fc65e831505db0aa465242eb85520e3c65542a987321a9435382eb05da1a5415446a785e631ca352c65119051a5662084bd18851a3670280071c0d19f672080051c85178e2f18b0f1e160c9c78645e39e16178c78646799eda0f5c7b746679f720a1c7dd439d9f8200247e1439b871e32bc1ce86510582322a1c7c39b0cce0bcc1c746678ca2321a32bcb171c661fdc71a41e783ce2c4232ac33108f1194e58886190f2e1c6a328cc7d010a31fa327ccdf19c2175c2e8826e892f2c4430c8797092d192e24c85808c9309dc1324647867609441ba4633893e198a318c60f0d2118be3e988508c5b288450343b19ea20ec47a9462b8c3a021438781e685571a2c0e4868e854f0aac15382648c472c745418be5151507c60f88b108c432c6c1f683c6882f105c58e45f5961e16c426c85ef8b7a09ba0cec19b033a097a2ccca9f135e2a322c7c7f5123915b658d83dd02960efa29bcb470381070e0fa811b0385010621382650082031a297c19d00e1147e0508b0e8a3b0f5419d836a8a330db41d4c3a90756099227fc34f069a097a27dc5e3161d138e45388ad04dd136658785b102fa16b226ac429067210720f6cb17123a123c489408983ce) (ReplayFast.packedGroup 6 0x107219bc6990bf20cdc5cf866292cb0f2c59349618d3209ba4afc6f104521c140c0826e92af2c5c56589538a261bc24a7cf4b0f7e16bc48ccf591eb615bc79f8f448a1b01ec48c42fd9b7a1ccc6df42a98a1a1772146c2a9051a0bf24a2ce631ced06266b381891ad1243658b890d1621250e3818b2892832c5c21f809108ca1fac284826e927f143c131409181222c5a49ec9270a121bca49dcf331e8924d61d983f8827f04c430c813e8d5b359c3568d68923f364c6cd491d9622183434981db0c05246e588860d0e36076c3494919824206ea48bc42b08391cde6de87371b7d2456090837083971c640e585dc92271f2c3894885910a2f6444349119d623ae2487ce2104b2388a47cc8f9162d243628586f3035e1c621d2c3a70749242e38281810de1213e2f585e8827f04fc34947278e421c9a1cdc26f07361f4c5cf884e920f12ec587486396221c8c431427d8bd2098a0c7c18f04f91c9e3938b28920b3b4c77349038a22098a47fc321161d23f61f686f684d309a41224229962e1f9c3828229111523e647c843f0de523ee22a826f0fce222a47ccb17175e142c45e48f7861a0bda47ac7d5109923be5dc865c91db3d247ac48e786421632472c2e504c916be34a86510aa61d541d985e707f10e961d28b2682bf05040af85ae895312a42af48e18e4a09ba46fc6350c72098a46ccd9b1b6120164028b1a91af212c5e9884c919f12ec2cd48c38302142c2278b1083332c5c58785130de611cc0cc85b291831c942858718917b2c5c21f826f0fce1c12456c4ed09c905ae251884b02d61972455cb110c1a1c8c38d41df83be073438d48a98b6a2eb41d748a7894216f42c348a396360f5423b48a1961e16ec28485b2913f10bc20a42d187aa0b4244cc50f09c922261f383c890fb25f425284f90f0e160243dcb110c32144c56985dc90bf1df442f48799146227c59448778eee05c243ac0a5014e097a439ca4b0781219e52583f711011f463e8862490cb057432c48638c221c6a430c77710bf18dc3b7485d94960f02246c14909191cc636c8839106e14ca395c4550e621caa42dc64505d91c2e1768bc50e152166524813090af126c06848558c86190413148538c8a0efa41fc14b04bd20f624a880b093e1cba41cc63f0c7a098a41bc49d01a120a613784550fd2222a412c9b11366098a410c7cd0e25203e3bb863b08d120361e988048f9f26c43e7480b941e284413748098c76010a403c0a70fbd1f3e3e78624900b0efc5b486f68d8b0cec362480382420f8412b838f17120da2400c7930ee614aa3ffc24d048914862908b1c83532c7421781a5082d069e0d481a704bd1ff658e842b034610523fdc251048904be09786fe8ff301ec16a47f786861fce214841c8fbf00ec0a884008fbb153427247d9936a26dc131472b89d61cac22a47d7936a1fb438947c9962618dc3bb86e68f8b2c4c321855905d918861e98b1b066218823e1c3d307851f067988f468f5b3cc47a143fd9e4e3c0c1fe47659dbe3bc23a9ceb51da11d4675a8eca8e9f3a2474f438b871639ca3a4ce5f1ce51a3672f8e788cfb1a3433e47479b86375a3a2cdc31bb91d0e3028dac8e83365c6d6473f9b2e36ca1f4c3e91b050a861508d5e8e7735146af473985423562364cd451ab11a9635287531dc11a9632b87511d99195e32b874f1d6d195e1fd87491d410fee1ec87471d150f661c586a51ce90e2e32b838b07b20fec71446578cae39821c5c6c907161d146f746c98cf21d0c6ec46798cce1d046e246678c0a1cfc6d746058c0a1cec6cc452d8d361a74296460587d21ce46c2457780021fbc44588330f890fa61da83e91add0ed615083b51ab50a861d082a11a8d00be138804f005d11f623e8b1a890719044d982750c2a17dc241453991a213b413986c90a1e14e2280c275136e1b5c2bb44858f5a181222ec9a50a01087622e821c85530aa43b242fd8552333c17e867919cd0e8615483a10cce334221dc48508751d76242875c8d2b1a543ae47bf9e9e3d7a3decf4d1ebd1eee7a78f5c8f733d347ae47b79e5a3cf23dacf2d1e751ece77d84028f633b6477647af9dae3bb23d5ced91dd51ea676b8eea8f473aac761479d9cfe3a523cdce811d291e267408e968f0b0fd473543299bc60ca23c1cde506511dc66dd8dce8edb36e46e7476b9b7637423b4cd8f1b45002e0058d7a8ecf002c6bc4765999e0e82154c7650552329a3b2cca319750e767d8839c87f33ebc1ce43e39f623ed21d9cfaf1f69028e0518d62870b028c6b0400b8146002c6b242eb870a3522051c76507660fe41f180a305d6344a3b2c3851a9d1d8e1c28d4a873b3ecc1ce45539f4a154a21dcf9508751d767c9843a8d7b3e4435e47559f1e1af2242cf6b09091a567b484848ca33d9434a461b9ec61942201cf0908050ffe78383fe8bc73c1430d85e31e21186e30d8f1c8ea73b243a8ceb30e9f3a743a4ce870e8f39c4352c6571cb90fd671783f487e338b41f843df9c560f7a33ece2707b1195e1fd86a50cfa389432b8e368cfb19f472246a59c9e3942194cdf506510e8e6f983a2872f37c41cb468d9bda0e2a1fdc74507f61a346f586a51bf51a363468e088e8b37543a1cdc10e8336ac39fcd950e77360439ccd6b07d3355c1dac2a11a850e8667282fc854319e415083e9076a341c67183a08543)) (q (ReplayFast.packedGroup 6 0x39b258cc3f11cd12ade1f88e6687ff3be41ff4821821e20824cdc2ad133515662ac8b1a8ff310e43fc49c796261e7c4e345f5823a17d251ec81114791f464d887d0891b123458d4a8b90ee2c4a3ebc8cd0fad13c636084f10fb920064008b12901b203458d43c794960f1a52bc43d156d018e02680628a9f23242a742a791360a9c4528a568923127424848b987762a2a154c2a916211c2e3858b128f9f22e43e746218c422c6a1aec07f06b90dee12c837a8e771d8c39d49d993b22c4258acac70dc92c3655186b496170d1c1a4825e96131b0c2db4b078f2e21543b74b05963a13fc20a4b03958e1bba580c4ff04892bfe2a48afd8f2e1b3c42f445f88be2c5a4bacb1d11662b1c4ba4afb96362be61e983be95ef3bdc1ff4af5962e22d4287846495e72c5c4598acb0de52bc610c826e95df22cc58e46918d3a1a42576c36d06e6048c1eb865a86830d041a1825e949f0c8418040e3961e038c59e80468f671ecc3da4063813e051c4da406180c2018c0df45e39dc601a65278ef30bc5019e033806d037d01960328069037d2bae2c28b9b0b0d258634e896095bf1b34365826295bb3b6c1748edc81ef338466f80f713e62c3a556caad0de92b6e1cc8bcf0e112b667418b811d091d963b283fc95af2c4c31b87970dcd232e4658b16818b20640624ad19e5e3cca2d6cb0f132616b2566cb1305da2ecc37347198e322ef438b4ac58a122c5a4b2c6bb0a2222b22a1c54309da1aec4b240c181820992561cb111b4e1acc560cdb11b8d27b625289ec957f3d6432844cb83ea132a55dc2af085e107220ccb1d0896067c20c4ab5962226b40e581988a0f141c5884ab3918a232413149659192144427246558872095432a473787a22592345cdcd0d16369c6d845c78b8e2c3a262cac70989149625c86390932034217ec2fd0e6e09ba248c639092112ae4b884a50b050ede2558b1287633d447a983b1076d065e0e587190a4a040a0cac195032e2c9a04ec09d013e097a545c3b904ca28845454ab19dee3d241ff87c388a23cda2acc3f70f85155e2ac855704c52abe06e8b4d01bd2aae04286f0955326343784aa785ba2d0c16b4043962620e40214a8d821204145468b12954b1e642ee4a9d940e2efc5004a8f8ef213e42c04a8d8eee20e43844a8b800609ba544c7f10e252a1e4c6859a950b0454541c211037529f608c836a94f72c4c36187770dc1085e10b81ba94e72c4c1608227141a1c2a538ca4906b5163e4c6858e8f931f245894a6f8a222152264c4a5099129ae4d78ac7151d1f263cb87c8913318bc746454f8a9e2262444c3cb111129a61eb83c08bdf16ec2f7408b8376022c0df40f189760eba077c0ef01e22c9a430c79f10c1180658e84290c01299e1e9838e83532c74533834f035213fa533cb1d085e1ca420d81a3053906a614e81a894cb10ac4b54a5f856e23da52ec5510c7e12dc41b4a59885e0b52255c5550955295e13c826e94ab0a3c23448218fb22082529c97913062ca24e5c25913861c4a4a7cb130a922ba437046c78d8e253a4e3c53d08d116be36385ae8f67271c3d943fd9396271c1fe461b8d8e186a2f1c9c70bc51d8e20287628cfb243c33e43df921e0f7a33cc40505e619e46ee43f1921e0fc23c2c90f0f090e16202838485d7101417542a185e6101415040a3880a028a32bc2f3121e101432b8eca87b3101448782f307b10e2e1798405121e0e2a3a1c40505e61d0a333c40505e6199a1fdc2f3080a243c1fd8e9e8e730bcc202873894a30bcc20286791bad0fa620282f307d10ed620282f307690e8620282f307410a3620282f30519181620282f30c0a36ca3b4c00b0ed11a56363869488771b1c21d475d8d8e1d72328c6c70ca11ede4e587b68f6b272c3da43ff938e0ffa201c9c71dfa100a527c9cb1e5111464e58f2a87d715042a282628457260c37a413788a20fac192822b026d04ce09986fe8ab7156c5894a4d819a372a2facb0f024a12bc2fa4a2b8a6e127c34e8a2a9487292c26e4a3d8fde244a4baca9f12e928be3318a2b97761972514cb1b07ee054426e4a27897629244404a259b7a081c6df4a1b80f610e41694a13963a1b3c56586e8941b1b3c58849fb8a16040a4fccb111592186438d49f399c2170c66f47e3962e09bc3f181ec93db1e1c32d49eb85e610141da86d501c927a61df8b8f0781279e4c68962927b24f458b49e396360f740a483c28a1b10e428649db853e39dc72d8e628f7f1b1c7a589190f7e1d7432889c58aa61d542f389c493b31c545e485dc85531e6436682a89387204440a82628ecf18c44c68608801710143b389d91aaa06244e1800a93b30e140054189831235024e5cb1b1e460cfc79244059a06048c68242f385e6129c20249c79e02261477f49c59f6e0e724e1c2eb0145270653e8a7113f926fe3e387e58fca1c4a107c20f140926f618683009183230458849b795962b5c20d49b5807210024d6c5b3027a16b24d5cba70b0526a62df85c11651269e587826f096217d24d2c3ef0791268e1b6836b01f60e924d0c7f51411267651b85ff09c1266e12882668433212c10c884884cf099c1224999807a1002294cb0f0a2614a2107c20f13f9107e20f841c930f0f541df48f588aa23d4137497f8d3218341a9439b88aa0e6a4bac9af0ddd25ce289871e85470a8c132496b8896) (ReplayFast.packedGroup 6 0x2c5c4cb893c895f0d2c13784af08592fde4ca89890ae12f963f58090975b17bc39749fb962e249c4fd49358d9a24d25d4c69d093e1972487cd55121d055e0ab8584860b0c7418282f8926b1444598490f8e72243a35ec53d0a922fda2f3c43b0d7a179a314c8b30c51243e36a80e48beb045409945b5961e1e7c1fd412f9b7a04bc6df42218bde17d42578bad0b6907c611081f30c3a02140f846ff822a1bfa347c13d02ba1a3a44fcb1d055e227a20fc443083d0116011804487170e2c3a748ff9432287c594489b8bae09ba352c6a5162d1ede25b88568f5b28841374755913609ba380c13f04dd1a963fa86a48dfb1c0437e89fc8bcf154c2f389348d4b2c5c4cb85898a262b4c59744059e7e3d143d643fd8eaa179a179c58917522f943db83fd121e0bcc20286a51de11b1e47f86c68f7f23fc3df49eb97ca2ea44f545af91fe16ba3a7c5890e9d19e65d48be50cf11e8e2c487a28c3f162430f42a197520a8232bc58917522f943db865687172ea45f2838a8e872ea45f287428ccf2ea45f286668e732ea439c4a5197522f9452843e997522f941f443b597520ed2146cba9051903965f280e48c0b2f945d486048ed32f943b4400b97ca002c6c78da48aa723fc2a945e791fe179a604c5891d45301e5f28d8a980b2f946c34c038b123a9a600c43d085616da5ffc3eb12c92ff63fa8a06808b01142004bfb963a106c5b9841497f3160423f828f05e92fde587832105e92fd617b8b5305fd2e6e3078a1117352fce017844097e3068437048e18e462382017c03d015600ba5f6c03d17092f9e090842b06d5271636e82f487f72c3c29e89971142269a1eccbe50b122ea41ec874f15b20fea3aec8ff0eba27125cfc0cd1b4d1d165cf8a8a818737246c9874081831d141cb408f8d6a2fb45a1406b8186023c132405580d601540604b6d82422db256ccad91cdd23fe58b8f9f15aa3e822c4ce9905663a6a103c585173a1622102c28f0a7a23fc304412f840e08141324117822e04ba5f2cd7d034235fa5b0cb1b07ba2012526cb111b5236d452646d1963a10a4157841483432c4c36881a1162111de19f847686df2c74157860081bf0dcc5b0836e8093012407e80de97c71b7458746738cd219cc1074be19756211a5eec7c31e912f6e40d881d04c520fe0a6883e97af1d1c33e45258a8e20742924bd58ea21d92118c7e9110d080e101823115392f4e19c842b12290826104823315392f265e88b1297872c5c3f58a9d046602425dfc32101420be25ddcb1702062f9c3834bb996360ce4406471384c62acc3894bb18206021406e410d823204325d5c971130a0bfa1d0c3a11753327c1478ca096c736746d88b62911b264c4464ba7956e39ea5d1c429067218045b9841a922b0f5448a4ba1861a028417d4b9f8d7e1b0413149f3823e06f21d0c3a1051a27cc665482387ba0f0240fc81f104616025cdca0317ba28125ccc14f02a21102183c31b060e0be25cbc14d0296110243dcb110f4e21ea23cc26504aa11e25cacb130ef21b825c9cb130d861b825c7c3971b8e376a153ce83054e3a125c6c4d304dd2e2625e804f110d0e5e3db83968cfb1edc33e43a38f6e0e8a3c1c7b70f050ca63db832887b31edc1ec438b8f6e0e2a1fdc7b707f514fe29f897112c52e1e36283d307912e16055804d080118ce309863297070f541e14b8187ae129410c4b7f92fa12942c04b7d963a2a8c45986ee96f30fdc1de4b77963a2ba446386e896eb14f43bc876e96e3047c1d58370923f1aac763468b9b961a2c359891e81ab036c06a837096db10e40dd433f867e2c6a5b4c4b5167d1a4625986908d47183c3518692923b2c4448e8baf12352d9658b87e71246117a155c4bb0f3e0aaa452ce83114a3a125b1c0cd1b8d2d7e40e84b9110121de4fe8beb13fd1f2635b8b130f2e1f245db887696b33cfc1be4a6b8f4e186438f47ad9eaa3d5c11b8f2f0f590a8e7a88f53144622e2064ce831d0a03241514629953e29aa2a8cb1b0aa22d9c3144b578cc62e7c330493d927a22f25aac7730efe2ca25a8c615097d2d36259869d0d1d2d2e58b843f1642142c2324b3d838206f43c6807f0b010236046837288ef18ec23b4635820e042c31a85f30c262cf25a4c1f903e62c9a271ce8309c63a125a3c6170bd12d1647484e496872c7446986e884f7173c13d45cd8b9a174c2cb47b79bd21e346f340a38f6e028c5a08d5c8147028c6ba4b419ace35a45b68d5491733d4445c8f52967f151442b4b3d8fb209f259dc2af11ed2ce63cb8b12966f05741374095837602540de413383360d240994b3580f608440dd8b3396de06e247ecb1d053a227a2a8c34511f913062608b1c8a9b15342a88262966313bc2724b2f962e1bc45f0870680cf18c44c682fe80cb0994265807900c30194033806101352cb67698f491dce2bdc3e14b2b864218223dac4bb0f69119e58b88cd08cd24b67718ee50d563b1c3a8455d925a1572592c6990bf61982591c7f5162d234e4698b1696432c5c21f826f0fd61c1258fc30905fd22ee03f85868f6b1e9c0984529961e265c29447719b7a08146df476b8ee21dac6de8dbf1b6a36a45bb8da688a325a445d8962830b160c0c285808807100c22843df88061ed21cbc39707bd0e161c28d748f6f028c6bb445188a21eda1fac4511e710fc61f8890f07ea)))) (q (q (ReplayFast.packedGroup 6 0x2fec20a8b110f322d2a655c151029e11025a5c15f0c7613720afc1a108d101de58b851315a61bc43cc81cb18c62d2c251815f135a235c0f7854c80c301dc0304ca98a1e1bc2411c14910452b066cd8ac118410a963cc82a49943115c5444c11961e304405ac0b501760a6251cca390ded213e0fa8ca08c17182c4274ca78c761372652c3f71452328c26e4c5d98ba3d42556cb0f02a2053c12f86dd1559271619089c4970f093c5c38ca3829e097a650c11f0915201e58885130f322ad2028c051100d327e0298321112e0a621b1c3d107960d8c5a4848a976b1b0c3bb8bb4993b22cc58b4a3d937228f25f7c6b517de16da5dac709176a1b9a64dc5490e112f066e383a29407281c5e08a0298c72c445698c6298db2adc6364c99894216f42c1449b8a8a126a2e1c5c3018d325e1d08c968f6f3a443d1452397ae1acc3db42f18a4606dc1784c978e7630e2623c33911452bee4ad895905d9281619c8afa841f2c4430c813f0bba083c38d45319cde18bc60944e396222b2430c853113f204fc107c17f041d09de5db86e68193032413b84e2844308841374907856e311a2d6c3eb1729083e502820f03be09ba21ac33b077d0f8e48385ac85fb0bf4001812e862710d4189439d87c60e722abc6130aad32563798bd90205324e58987790a9231da07cc0f9047122ae22a88aa8c1b2c443cb86b70c1932462158bfa991f067c55d410182023382467c997119d289e3fa8997144d229606088a5072d323625c8b3e991720fc1df4c89823a08821ffcee307fd321e0508a4e838b073c0e24c85963239ea455c4b3110d1836588860d0e4622aa47dc45511f612cc4424baf8906098a13ec85504f9180e5d786029907052c37f4c81958e11140d94c7f8dba293a177cce105de337a2fac14b0be904c642a826309721e5c0984bfd8c32083a1fccac717f90ece1d983f8988318646204c7d897a26d263dcb130d861de44a74c798c1e27fa63bcb130d6e2b0e3cb846882b7056c032468f8d1e09ba455c603175e22aa547cac31841126e4be849b151d31d65ec89fa9723227c5c881b298e72e4420a4c718ef2271a637c28d0d9131b673d8c6b9d223012634cec50ea1319e1578c4786122fd20d9c2af03651e9e6238eb88a532c3c25d87a70a51315672d8c0288ff01fc23f4c4195a61fd443b473f9b26366c39f8c4098773b547734c038d1a18bc61b4935866610ac20c47b79b26199c5eb8b9f14a1022621784188043008404080888f07150449a42678572099a29dc8150a761eda31ac1110da618d21f8c78307e10ca619483f08f0b1e0c3c2455386521e121f1c55307c50ece2a983b28f47300c3d14c0798063afa602cc031d790e161c28c068147028c60343a39bc20e8a5e5cd7318092bb60a28aec9747315458e46bd851e1af25c0cbcb162508162a48204811f023c58e4b6997462c725aec64316d129761e98b8093972de458d46558042007432a49a5821e04444e54821821220824cdc33102920f544d2421b8f1a086a3e4cc3b1e7d09ee4bb827a8e871f245894335866a266a1b2c81514b9030e091836480db2d74061406b80da01aa33ec7430cf92e861578ba098cb25a44f346cd96221b3428887970a0d1a8e3c886a298c7185c55248ff91fe3d4a595c6dd16552a96588851315491d3e3a4874f1d753186215841498bf3b9c7628ed297db09841224aad81060372297c0750a5d26064c08aac94a3294433e4147828e2fb23bac7810eea179260ecc1d1ea1317650c8f5293b32c44569879713b12b3e3cb86b70edd1bae56786ea98b718c40704b639b8e03025aecb5d16c531667628ece98af14cc3144221961e04941104679855e0d621cbc679072d3156214829d17f5314e4058a06868310ac1a0841498633b9c6184065823610bc0324c518272098a627c1dd13fd3136072873e8e8f26345af47438e8603343a3461b855e2c7a2f3c6510c36179a625cb1115a6144c3d389d98c322762604ce8f181131263cb8acc988f398c2194b5d914a371a07ecce101fa337a0a2c37316ba0db208bc145022d040666f80ff81fe0402598cb3104c522963598da88c93229433e43b99ea23d4c2cb83bb07721922622ca0f0fd2281a621c3f51e91229661687468eab3a0c74288a50ea9285e50b89a882af055c2c0489991323022219ce77186d0e9e21983a706d9310606180cd1b8d30fe13c8264987b377c1d14c3b96b20e1c06f4c399ae2301261bce8d181130d60d181a504bd30ce75c8ece96df2dbc0f44c1d983a3d4a618caf70b5d2d6e0de8b5b037d30be0728d9c985b03943a04c2b9cca39da614cecf184f3a346048eb8984b04bc00282fc818736740614c23800a193a3aec7c31f1a1d72061cda7158636c40614c219bb60e5a60fc0e51b3a36c23aecf491eb219443ae410182022c9a476c42b02420f841a0836a8b5f1ee43e188ed0b5d30761dc83bb04c9306e3cb897e98331a642fd865e982f1d9479a47df809a027c3ef4c158f2e2c4253ec42b14f913c6131850f09e12f2e3cf855b17960e6214fc29f1cb50c4e189828698271d243a746bb8f962a2235cc6b90d76098a557caaf161d2c2658e8aa31611304621380e0981f2c741578ba28dd71e843754c0d8be60faa56bcb130d9e2b5a339c67312c121e674188791d09127e24f85bd0e5d302e30985e8927b) (q (ReplayFast.packedGroup 6 0x1df41fb8ca703e213740a4880d16fe12944be84f503a61974397815d04de1f4c2af4077808e2c745748bd1193a239c2c68b17161e18c403b89cb06760cf46518875158e01cc06d8b1d00e603bc2cc80850db503be58b8ac716220764289846681b7201c2cc80850db501de03b8047163a2ba41fb8ca711ce2c3c3be879f0a5501de0238b1d15d2239c29e8b0e808f0ce403b8bb712ba25341fb81f1008e329c3be84dd02922ee45bf84a5095613d40e9865d04322cda023c07715d225541fb86f709ba0b1c0238b991452099a023cb99190e03ec050832100a6012c134824504c20f2c1068b17052e11145978085155e011c0ba816d045e109c077811f01b507ae49281ea858f01dc1fb84dd161e2e645148ae912aa012c1068267986a3182106c269041a2c442158bfa841b162458b407780ee2c3c1068267069a0d3c20689c484cf083453c8a6d00ee2c3c19083f7194e07c437b84dd02922e644738bf505ea0a3c3be8985094a1cbc0c281d30cba05741378b2110de2972106c339041a0ae415d8ca484772c5c56989fa841b0fdc03b8b0f06420bd405580a9051e08343be83410f2e2d2a106cb1108562fea0f8c3d70ded01de19c8077047629e453683f7194e1bdc26e83d702921df429e849f01332dfc25284f503a60a6a03bc3390a7a08ec1fb8ca7059608ec1fb84dd1732163418f831b0c62239c37b83d70a7a329c4008a7914da29dc5e88ae515c2012c3bb880d07960f44215807708560fdc26e8b990dee0f5c514804b04ce30d44b58cba80ef01dc0cf841f058e08340398ca504d2255c23081f101310b2e3cf852a80ef01dc58842c7883e1cda11dc33904750a6e58b843f17ca09ba0ddc53d0efa074c0dd423b87ee32b415c82bb194907663af8c630a9906ee3be8bac80c3132c0308264831f073c0ec81c0821b2b1c31140e98336043205ac25f033a043204ec97d094a157a04bc77d0139012e31b804a80a3122c0de807f16fd012e0748b1d162e22cc05a809700a206ec19f8ac70c4608ec0748051163a2c5c45981bb067e012c563818f0dc908ee587822700a62c5c563833d067e093c12c83210dba037404280830d8a09c42998a8910de119a0c7c53d163a2c5c563877d1166063c65e41bb812e02d40dd80e9006a2c720ddcb0f044e014c1278321155a15620c7c9970fea1b6c048859111ba23a42c2409d87d61c22028c04b012e02d40748b1d162e22cc1fb8bd1049e20341de833f158e1bbc028809585322c72028cb0f00a6089c1908aac8097025c05a80e9163a2c5c4598ac700a20634129824f012a0cfc19e835506ae188c0d0884f0916132c025818f161e1f7c04e842704be020c29a418f962e22cc1354099962e024450089fd04760c8a04ac80d012d014658e8ac707ee2ba45e4831100a2094c5bd880d170e0cfc19e835506a20d5c0528b7d01320be417b831f00be015c04a884f091606ec0fb81f90996085414d818f164d08764bd821c853312944be877d162e22cc2e4832b197a16542c888e908c909b62aa899104d907ae490843f094607aa136c0c508a1063658e86c31619062e0c6818b164d09ae1b28a3d0a65085e5998216815b2c7445984c4812f025c252897d016a03a412c83f704da02b41358b0f00a6089c1908aad14d2157a136c97d094a09641fb84f10abd09ae252897d0efa2c7458b88b30b9214f464c85bf0b822b1c1de8149197a1e942ca8591128211940e98925147628c4594421d95c22a6437a4097816a03a458e8b1711660fdc10e8ae904da2c3c0298097067e02b4584833d06aa0d5c04e8ac716ee068424581f50642304204bcb0f12d203a458e88b304b20fdc278827f158e09ac029896908ae09cc190809684d72ddc36b86d90a660314544421d85320874056833d10ea09aa14ccb0f11ce0b1a13fc819059509b658e8ae9162e15544c884511032205c2998b1713222c744598ac70c461ad422b854f11d22bd210ec26d01d22c745da83f709ba053c04c8a29016a087418f82c70b19026618d83070b1a026443a420d964e2d2410681be84db0fdc13680ad077a0cf40a8887514bd09b613680e9163a0fdc26e8a29016a2f2458b831b063e2b1c10e8b7d137226ec2a6879f101d09b62c682c684d70b1c47b421d8dee0d841b1819d04a102d60748b1d16221b3c05a8ae90efa152438440b5816a08740748b11163a1e6465e421d961e0c840748b17163a2c4456586cf16fa0cfc10e83f7161e13740a78a290142297a10ec87d051e182205accbf07ee2c3c1908053016a0874127880d06620cf41aa83570dba271417c83bd10460c4413f830f19460a6402b805f043508765878321043a02b419e86dd0c11087612c83f709e212944be855e843709ac0dd809504da087410d4cbf96221e640748b1d197b1df429e852a99772c5c58886cf116618c4190807684ef09dc4074b8382922e0a65cc63b077932de31d89ca89e30f5c37b4411882213c2659c6b70f3211a2658c3d503a5328e0a88ca2812f09641fb86f7194a0f5c04b8cb095d7048c1b841438d620c8a074c33907ee2bac5bd86f681b7036c0748142979f1ddc0e94aeb86720964252897d07ee157c1eb86f6907b3d843284717907a125427a8aea83d707ac32e47158e2a1c5c5e78b1099630a64409889710a132be0d28070995b10ac19c853d0efa) (ReplayFast.packedGroup 6 0x2c6a0d9c1b316391bae5c88b1c8d77291c375408981122c72303c8b10d75104e58e8607082516de58e86ed17d216da38cc7191621189e3138b1c8a9f19042a746039622180c38d421b8582086a02eca3b00b903a619e80e881631e2c05848bf917e28f245ac93516391e0e45a8782864f261419347318e623b6a46ecb15163900960848111163a2b1c01248d7887a2a8403d8a84914b202c13787eb1539139e09088a4845f139c11748a587c20e3a43fcb1b09ba2d9c37b484d96360cec40648498efa16fa41bc9af1629055e3be8156900f328c2564801962e2b4c4a9427984f21b8a3dfc96106a5108e277804285ab2fbc58e40bd88461c12045cb1d186a227a030c42f033e01ec16a82d9011602f403044358872094421a4645875a19122d8c12b0b6106de0db8c508ebf18c44cb851f05f51cfe090843916662db20dcc1f703711cde2258c8e8e633b7456e88e48e5b1f9c26645b1961e17bc13785090b611bd63be84a50cb51b7e12b87f8819f033c06346b5849a0b5234bc5ef0b051a2e36287fa8ccb17c44f643a586620e9426b41b980f206e232bcb9d1099191609184d68c4b09441b64605885e0abc16a45f78ef2160c2c284a109e6202a2e4c77d0c6e28aa2dfc6371649169e3618aa10ddd166658d83d3067220122cacb0104bd02b67c583f5015a2b443df459387ae0efa2c8c63b077d163e4978937165116363e68a8885e7195c3b282f30b131aac7584559949221da2a7c6d7086115363fa8ac7087e1c1229ac98d01b1132603f807b099114c655584fc8a0b3b9403444e580fe0b52262c18512c112ae2c78b1688fb115c13181d50c4911c636182630fb217dc13e44659626215423844618f221e8419141c184160702228c3ef13c5111630a827c886b048428e441f95d22fea206cd9b149a36dc34543cf949231021d5c28f05e901b61d087631aba30e46ce860500da03021cfc85518910e5e44b888686c72c6c0a483d508690d8631b833686af129451b866486ab0c3464343518d8213921a3cb1d08560ccc20a43418c8a1372195c3cf07810c7e58d834709190c6e33388a4862736a4528430f91fe3d42183c33f06721bba0bcc07302f10b465c2825e859725f411642c786620ea448a429d87de11f205ac6c501690a66396872a84db18c40428593161e028407980e284d7396c298426194c2296c503422f8a0a139210ec00d053a01d437d421b810a169c06e4219963a2b1c5bb42178db62c7210ac2af168508361ea8b1a83b3281458d40e591662c5a060c3a10ec6357461c86c901ca1cfc6c98667072e2e7c0604199851e14aa0b6c4a3145d047e4be84a50afd026608f83ab06d9011e31b81990efa026458e8b1703b22c3c190804702da29cc02983f716fe12944be84f50e5e2b1c3fa820d0dee2c7458b88b3161e0cfc19d833d0dca1b744748bb0841b0f5c1e983d503a619740ae826f0fa6157a0ccc1d9008e026458e816d161e29cc1908053155e021458b8ac711661fd40818199163a22cc51e887f10de20dc39880fb168a2fba0ffc81318c907f61b2826283b3026401a8b1c83770f4410a831282db026458e8047051e05b419f86df162214f458780530642089c58b80dd11662b1c3fa808501061ba437286f102061b1436b86d911c609c4131886f151106660cc8b1682f30484541416d82f20a3c29e8b0f00a605b458b87f501322c744598321044e03740428ac70206011c1eb83d307aa043437288ea82f30fdc37b416d96220fdc5c186f701322c74367804707ae0f4c086862315962c5a086c97d094a05b43e5810c82db15043be883907d606d432d410d83fa212207dcb1d08ae0432057c98517e902664e5833905a202645878321196e10ac029877d01f6068402383f717321af420a8adb073229cc5888aad000214cc24c84f10cea197204cc9cb015e0ce41688cb708561df429e80fb03420fdc0a8814f19560e7c656816d1502127c2788098815f272c5cc80fb015e1b0c0d0833908561052057c04701f605e40dd833908562c3c1908b0f00a6053c0a881a1190e10540578a0c837710ac0d08339082a1b5c36c826d162d05e65cc80fb06720684215841511ce2c3c540826a811b02341b540b988ae2d1a057cb0f0142089c070819f155e02bc05c8179073d03ee1fb80fb077906663fa846081f7011c07d417983a206fa0bac77d193505b62228b1681f72e6435e8808816f067c6d340b38c3e1ea2058ca35130102560d0870880bf004c00b805e80ef26b40cc405f869e329202ec77f0439016636c89c280af21d417b404b92c21a5a023c077009602cc19f80fb008e2c744698bd107ee2c5c5638cb90dde272c651805d00b202545878053064205e406e404b81f61df40238b1d00ee234c5e88ae515c2012c1fb8ca703e21bdc26e8149029e2c5c563880d07a212940e9865b03d6048c0b68b0f00a60c843fa8705020602140ba80b1194a1b7402f805701ba0b0405b852b137626e41f540b7963a2c5c56389750dde2df421e836d070602dc10d4175993e21bc46b416d92fa129465e85c9037616542c881ff098503ee0238b1d15d203ec0238035163903ee587832101421822077c78d042d036e34e865e80ef011c58e8bd115d201dc06d80ef067e32dc58e8b17053222cc58140ef961e0c8417a80ab01521b1206dc0770d7a))) (q (q (ReplayFast.packedGroup 6 0x208622b861714e22c5a2bbc51504c6270c41088e506722f8c524895f0aee222c3088835196217a2604c5450a822f1422b820516360a3c58b876716220fa45f18263162e185422b8a7097df004c10e4bed87061fea5f1cb170fea23344088a4917c6257a0e6c1cd07f128fe30a8a70943328fc50c83f897d313ac5948a3f111517a63fa845713420eb42f443c987aa20fc1e44be58c2a140211fc791047d0c4618882f897c7281c0e6835a950b183c4afc14112bd29f65248b4d069609ba291c07b085e148a298c32d0c6214c2291c1a315090d0e1a18a7c8627148c1894179802a003461a81788d4f03dc07e86a70c9d2f361eb84a50abd24b63a9892c826329240984bc987de27f25e2cac7162d245e0cf8916977b2c4c42a878a976b2c744598acb0c4d2396088851511c92dd6147852a96ab258431b8777066e09bc251847515eb197409183d706d528d609281130f2e186402549f98dce2edc23443c587aa05241e249a59d621d4c51a414182822202476c81311f5237e25281849053234c58e417f94922c4424b89f91592186409f817f123617f4504474984c617c446f471d885e0d1420e46df986e302456c87488cbf0c5c36f425b8c822dd2011c02304bd093e58982050ef21c22123c015049e23b211fc25d04b6091c11f869b16aa1c722d3cac70b4d17a626b81230bd2098c28a89a506e711641b9403380ea00ca22cc43d0852189a21bcaf50cbd00de01b8b16850f115422c8a49096620a2109c43704260c2c14346ff869e1bfa5d8c6c5114526ae22b8b1c8b0f26ac2c34b5d969a2ef4348473392822b1c20941fb8e6607ec588418d963a22cc0c64415857a22cc20a49c58efa2c4a18dcb1b163a0ce418d498b869a2712129c25304c90cae25881cd03d903b61f3832a818f0c5c4c5403f80f603b401f80c6853312ec14c435f82920f541af481990322d723eec6d90fb91196589853308c92d9e6aa86d514192d7e2068c3c898b131432e4b51930a0bda554cb5108f9243e48787408e271fc4389427984f21cc224cc499145d224e3fa8a4916bd1ed65b38eda8f372c5c3fa8aa880af0c3402b47898f121e6c56c8e7a81e303c458740b79b9602dc6da472b94921ed2364c3a10d9116e62898299932e16e2018c89311220a64018872a975b15245ca4b9f96360f741e14b9d833e31dc58845f7892a17da506cd5d1871109e6e98c3c86bb0cfc1a28a9c85a7292c581419183220d7210cc9af043102ee50687f880ab015421380bb05a52e66160879703d12e46589879f02e10b864c687ed0de103d66da8dca813703d4170809a918703f461246f391861bca219ce6f0c5e10ca025c6370095162e27c858a8f032504431422b8f022b841154b8397062c6a5c3c5ef16652e0e1fb86ec870f0cfc5258387140d080e3f5820904060cba522ca4516392cce3bc8b32831f1bfc08a818e8caf1f3432b470194960fdc4ff87eb10aa1c020a0c1411115238613788e10a161c7a5bdcb110f32144c0e54659894a19625bbc6ab122123264648ca88d6b0adc35a49738f3225ca124c24917d9296e13180c514b50b8e76d82e31db92dbe03f8206931701ec21786b48b832c7436b82188b672c3c2e0898b0b652dae3cf8c88915322a45874b678b1e3b725a5caab0c1e15641b94b4593721fbc4d24b3389e6081a597c839146e17fc4f64b239262118a18cc1230631199631e8664962b115c52248b7894a196a394c94115961ca2236c8b3116e254a0a1c46d02852be657c8b1a961b292c43f499d8eee2672347c2ab0d1d0f8e587879f0aaa0f8a584c2631386208a581c63b09b90eae587832111a60eac5898a7915021df437048df91be302a580c5ff13592bd65e28658854b2c3c4cb82a495e71c6c0bf85dc93272c3c2aa899309b12b6e091812109c11fce15787f295ab1b144064ad1894a2672557c7eb12561c12555ca2318f12a6656987f513fd2a0e64a8b1694e71b8c001873094d3264c409853e94cb230422a4a6192822b2c2094a5b95661632528cb110a0e142c5698619123a04fc137880b0fd62822523cb1115a6083a489c45709c5207618e830305f518e619f88048a3b094428e42e584aa0b9416945479386244a068c4b9103a151c31c849901a1079e5b781e6948b2b1c46e8bcd0dd128f60348a3598d23b92515c4b90b35283612880b4940b2c5c2858927159622cc63a8af294032c74639841693f7173418749ad9072196a4ccc011001e12f425d8be31331267e3cb81709303250456984c116211cbe3978185166d25ee5cc84ac86ab0abc1aa4969897629242354009948a00224aec22700a6060a004c99f0011195e32b88508a1b0844286495796e22dec04c495398c22c724a0cad5162d215e40a8856926b14f427a897d0b7623fe252877d0b150a563188295099914d60428535162d0e161c28d6701460bac6a08b6b1ad10c6e6488b1c81830c6c0604445820e1112473c3210c622c8c2664737833e29921f4c3450e6d01b61f4806c8173041c05c42d199460b421cfc39f1625099e1338b1c812f025c58948ab823a22aa472c10f194116b62d68b1291c71df4589475f931a1d7a14cc23f053111462288b1a843b069410e458d9362163202fc05f163505d60ba8b1283ff22bc0ff42a5854a2c3a458ccbd1625208e3218c8c8f1731c458946ed9046) (ReplayFast.packedGroup 6 0xa419080dd0a690b861708ae90c6225c44b142e184362c5c170898d0fda279c55e856912de13aa52cc77d162511e65b8847885bb01ec52c42d785ba2a9c16b807f130a1de42c04c499636004c007814b0e8931065d98d930819306e58d83f710fd2ec67318bb08b171de42c54bcb963a30d43754ba1851e05c25a0c3f3164d2cd62e884f30afd2a161ea814d13d12a065cb89e893eb18dc60d43618eee0d824e0cb130d861e2a400cb17132e2002073c8df01cd221e4b889e69063399434641d583aa20c458981d515921864367879707d226e452487ef14122044455810902222bcc0ef826f137e145458b483187d22c4210ecb110f2e30820f2c9f5162d075659a8a4913721fbc589817f1382075458b88cd158e29c4307883103ca319c3be821d110e19ec340852a90632c5c40888c890370f545f3421d906208720eac7ef1372042408881d51036292458b8ac714e22634542454b9592152a4e0cb35138218c45d0898d162d2706589817f14921fbc5e584b3138226e43408a71162d27065a08a791502270433d82ec968326e43f78b40979729243f784cc9683292458b80bd01b229c41fc860f091d2cd65878b35132e2c5a59aca49161e12ec3f784cc934b2c4c3618a8a925b24b44d247d78f9a1f5a26ccb0f09761364078427f84fe2c4a568c3ed0ded22de3db88b70f452a960528a5e93e71b546378c2c83eb07d44f94a4598d6301445bcad91ced02b677180690159045e3628116895f1e7c31b84ae8c8328dc45b46338c8218ca51cc10b021e1b6404b49f78662037a3d6c9ff15561eb21d0c3a118722f2c5a086c88e9f1d3c76749f5931a257a4f8c9410896281a4f7c17f1725272646988dd162d25ee5eb86d5185923b66268b8f162a1fe60668c468e8f0c343fc471d9872062414646fb8a2a2912077c7f908720944077811910e9192e27685410b010e5621c8b3485030a3401a8cca84ff1df40b84089946e23b2038c9af163a0abc0448071135e2c7419f8b170a222c44225829680e301c458d89f513de209413f83ed0e8e2c5a13fc071135e0cfc4128281147225c4138829701160e5412287ff04b209fa140c9af163a0aba038c9af163a01c4588844b067e0a5c4d78b1d055d01c60448281162602244d989b1020a1c74587807102610a064128511162d01c61388b13163626bc58e8089010a26cc4d8833f12f612b44028bf5029e0f5c4c28297072a0a0412285950dba30d403886fb00fe0fac3be864a85030964140849d0abd1c762898b1688331d0452641a78896067c38e40899626069c58789af13ee27c419f86eb01122c5c0d08aa4834f069c4d78b1d067e1064589887f16061bdc1eb8c67055e2fd44c2877d094a22dc4e4855e94031e1c5684419962626bc58e89f108321e6c465842f14012c063648c2c91db1274580477f8efe00c2428c03110a110664d78b1d13e227dc0d0819f0bb9101e4c688ec834f2c4c4d78b1d18822c5c1c689f713e20cfc62484070572069c138882508321b32624c33f052d310619f89af071a104a0d3c1a1034e3102623cda7185930966128b1a98832c4c2eecb110f2e1772612c3dd19153086589817f0d9e0bb2608cb111b5203346d88bc0851b0a3461c8bcb168231ba605cbe316cd2fb66a086d5192d2d7e3b48b5e8e03002c3a0876b149a2fb22f4c3ed0e01076e0ed85e885432f8c1504c059d263012603ce93180d1e8e74987a296333a44603478996321e225e6cb191cf92ade55b878897632adc73e43a39b920e8a58acdc918410e161c28d9e93d70e146d040a38146367a3a0c0a31b41002e051800a8e7727ac3a043a187421cea3b1c3a10ec50a36146873a892f0f5c52586f684ef125c58d415382a609da0e6c33f0399096e35f825a8e932c5458e46b98d721d223a2cbb11635151e088854681831d14589406d80da0302222c11108892a365468b1295ff2ba457f476f8c6e1e443b9876e8ab7156c589482192f220820bec17d162d28fe4dd8a3e96f30f4c5e643c5878a2c6a076c0ed16351bfe0a586fe955f311c58d4837906e2c72170c8c505c1086610c8b1c91cb2de458d4737955e2c5a369c3330e6d02e636980b89157044c455452f815214ba464c10911c9091e008824690472c5c4c888c8808b02ac022429594960a52347c8151045136626c868e9087210c420865a8b1b205c462858c93cf204c4f34a8d8a8a2a3206cc0d9162d2c063bb8b00981323444b24b5f8ed62d7a5f6cc3d06512d7e5af832897c70a343b14bc5962236a406680f497672c446d386b301e929ae2898ad314d52d1e35b810b0c7a17c405c4a138a2a284a4b4c2af0cbd224658b87f5017910f621e842b0c4d20d62248b48906722cc58b46678c82199a2adc6410ab5199e3cf89688627199c18948219122173c381452f856214ba2f4c11f030e2cda2bbca4b07de12fa0bec92702fa2a0a0e6c331039a122224bc3310dee0df406f421d906620d40bdc84b112a115410f810302fa05ec2bf417f8c6e152458d828f055e0bdc4c28359040a2c5c3b387f50a82151422b8bb3178a30243678577162e09d40bf86171636115c1f48a7082ff05fc10e8085092d05fe3678457168e048c30b842f055e2c6c58b8821068a05fc58d8345095a328c2808bed0c4905fe3cb8a4902fe2bcc0ef813f14a217a413782251799)) (q (ReplayFast.packedGroup 6 0x1a545ee8b2f873a3d643dd47cb9dde3b143d787b30f721a541ce83fd0ca23d645ee8af70eda3b3c75c86d50f952b464828aa78f662bdc3dc8bdd154b1a547ac8a8f87661eee32883fc87eb0fd43dd4a8587ea3d2a3e1c7c30f7529963e18f4a94733b5477447af9da61eba3b6ced31dd1002e005876c8ed31da43b6476b80161daa34acf8b0d290ff67c583fc94273e3434a494d9f1a0ff217dc985129a0bea501cae916391d6e14a860881df2d3c07740258eb60092389c71304c5063e0cd818e93f7284c58e49f980262a9237dc6fb163927264e48b1c933f267c58949f7950a2c6a4f6c787154d03c60788b0e820b0f5458d4089820a02224f4cad11635274651c8b1284b71e7c12d4547821e151a222c10b08891ffe15687fe925b27e458941e783ce2c421edc9e91635084e1ed82128dff068c37f40b9821602e242ec63b10b91c4649686388d431a8432e45b98f3214f42dc42a1854230e2358c7110e1e2a0a0b6c3e102d91abe37186af0d61240672d89009367265c26645398a722ef20c6cb1d15960632432c81317e9195e5888ad30cae2992363ce6308663ae22f8c5550f321c2a2e7c4a310c90f0e1eb83c28b7b28fc58445b9896216f42dc45cd93f6173c2e640699e5e3e3475d8ed51dce2bdc3e186c71e6601a42f88ee2901f128440749b1894a1344425498b8fd2223c19749879cb639bc3178c6c9203398c21948c1938608c2025c60f0095226629e812713ed175e67085d719bd08c622a823104dd2116737862f071518e67378c850c71203e2eb85868f9730b45eb87559cca39dc44c468988562dc233fc62f071507ee6df81fb1b790476089811d0ea9169e58e89af0b4d18e63178c6a878b2c6c1f783310789181e6178dd3151d16be61685ae8be33b1476744279cb631543468c06816f1d0405b84268b5f2f5c135453195ee3e342d74387870e2012234c3ef0292060a208c443083904ee22086d2827304ec2a085450272104458e86c308ae2c5c58e8ac716f9104658d8339082220141eb83d50cc9104609d854102722c6c19c8411162e25f41f587cb0c0e2de431c4411963620444e18805107217c41eb83d513d904ee2088b110d6e04e44be813b09f21a2458b865715a610fc460826f0fa614c458e880f08d114c655188b3120111a64be826f0fa62c6c5bc8339077d10462348b17163a1b0c09c88bf097a1fd44598ac716fa26ec2088b0f044e2c3c4be84f910fa23fc05080f30a6111a658d8339108a1a243bc867f08d1218e58e89af0a2a169a420c97116a11e0636f8eb8827304e42a086890d821de433f84688e3b306c02f898a82a7357438e4139962e054c09c8b1d135e2b1c5508627119a210209cc13902a5195e5888ad310c504e658d86890ef20ce44228657136226cc41283eb027211a232bc68916360ce44228bb9055e2c5c3fa87810cae1a2458d8339108a31440bf81d5101e162c5974657981e169458889411182115432b89d11492280a32bcb1b0cae05241ea83be8caf1de44c3863b165e314c32b478196360ce442282af14222e1c60787810b492e1e58b8a4907f121160d086c30da1054e0a981a10d860dbc58d44e5908a13924fbc12b170d00963b0802510711ec6518865c82a7054c58e8a49162e1ec44dd89b916111ec6342835a839307246274153962e1a2458d8c511ec2054c7778ec5055e10a419c8bb918c205fc5fd85a51282218c46087b102920f541df47b188520ce4157817f17f62c443598da70a7a332c5f1800b0eda27dc72d862f1cde3cbc7588d41051a1d045d984270f0a2adc5d3861f18d63b4c3d887b3096630c2630c6890ef219fc2344c539386164c3324c51840a203c4e54c319e7e1b8c2cb8c3082a7054c36186b71622303c58d49ef94960fdc44541538a922c5c344877913de1fd4409898d163a0abc58d8153181e16944e589411182218c22a8a4911152ebe3618b1c902f36a440b8b10870f0e1c1e0484189722eba3d2cc2f18211396420830904ae13942c047938a5e02d22d5ceb118d5168e00b89068ac330dc60344c3962e1e943c985ab0b46130c2ae856104dd20864c4882095e315244f7cae913dd1af60628af08ac324ac2b040af8d7a02ba358c6b10dc530561848c7e925b321449642e79db60b9c76e4a459cc62912057c0af0b01104625b8410902f30bc40b47b5985e3132358c6b10f6930164858c52948b2f345224bb78a2a1d22599c0fd0e71114658d8b0b08a12b0e0e980e6930f17fc320458b96360ce44c3413b827a04ec2c54ac18ba22cca553c5ff06ad29665b48b1093ef3e340bf8f8a81d72c3c04080eb09f90086588801900411f5e40887d693df231c44340f18f3e03c24edc3a913ed19265888da9019a19222eac9ef16250b8631d85d500522c5c589854905c22c4c0d0819f182a2b32170c97113ce231c17045d596262edc57480290c761df41578b690c022c440d08ac28b9b17342cb85d5061d274e637896f8f3e332a496cc6b13b6301246ac0cd1581205e6d88535819a2e3a1dbc92d00d10b8619c86d080532c4c31d8b1d15d200a40ba416d84ae0a2206ec62713a62a72015ca37164a25840b6826e80532c4c2a48271163a2c4c299881711aa2ba452c863b076e2c3c01580290a561e843c882e114b22c7431d852b05822c4c57483b704e214cc46a8b0f0056) (ReplayFast.packedGroup 6 0x369c61683a3130e2c4c3be86370f2e27d44968dd31dde23b44808eb9162e3b1476787af14721ecc57b818d165e178c7b08294831b3cfc4898bdd0dc63d840c6406d8b5e01b458d8b1303d62c5c0dcc68f149210d451f8913119e1454587852f03720c4e3fa8ac7067e07341fc876703d906e641f83d5077d026e10983d50caa17d421a8121087214bc41f825f008a0b1c265808100f206e4105809b074907ae2fa8435006a2c3c29789f704bd01b658b8f2f163616bc1898b1315e23bbc758862f1cde396c65a87631b26028c3b58ab1081a1e143ce861f019a35546a086c91b361b546268bc1130e244c2528a490efa18dc56387f503ae1b8c3d587b31ec23cfc03687971b5230b45b189011d7230ec57b8bdd0dce3b14767406d8b5e0c4c58d8b13122635040668eb11b263b147978af11dde18bc7378e5b196a1d8c051876b156210343c2879d0c3e35543648d9b0daa31345e089870c6e29241a586e30f561ecc4678ccb161e2b1c7b08f3f120a2bdc5ee86e71d9e3ae44808b6300da30b407e864f1b520ee45fe81eb14ee05fc42f41d78c1e1a644ff81d70cc51b9e79f87bd0dc61a3c51f851515e23bbc79785e306563ccc0ea817f12323d142de85e7045e165c7aa4313962e3ac46aa8cb51a821b246c98ab11b361b5462685af019a18bc7378e5b0ec6028c3b5840d0f0a1e7430f8b1b17822c4c6e98b8f12023ae43be894f07d200d45878eef199615bc198898706261e5c6d4864904d61d4c51c8af71ec2244c17943138efa253c77780351996374c31b868f0ade355465a8d410d921b54758862f1cde396c3b18d9301461dac558840d0f0a1e7430f84391e5e05c43738f610a822b945708a49158e0d2c22b8b2f0f5630ec3d98af70f861a541d983fd0ca23d645328f330bc61d4c1358649062618646708cdf0c9e15d42fe89a0922712cc3b3859a8bfb176c01345af96362c4c34785af0bfa2d1c58b45af96222c4c3cb868f0efa267c31b85410b5e2c4458987970c6e1df458d833112262d3424b8ba892272c4c5888d93196a2ac46cd8dd30daa35546a086c911da369c6168aff006a332c5878f610ec6028c2068c3d1d6218bc7378e5b0ed61e143ce861f118609ac75889011d72261c58b8eef1d621d4c51c8af70ade364c17945af9492244a202cf3f1e5e364c2f18f3312323d142f384051eaa1d942cb82a30ea21ab451285ae968f2c4430c8a49168d17f621c8331122a0eb45888b130f2e1a3c3be899f13ea18dc2a08a490c322b2422b8b5d14122bcc2fe4b4f81fa04ba5a3c6cd097d2cbe3718a7317520f5c5b847c19d621d4c51c8af71e5e2f7476282f30f5e3d443d98a23065514163d585e30f661712179c62f1e5e3b143d787510f6614143e18f33150a24642f38f550f821d94371827903f603f417948c39b262f5c46183128a333ac428c4abf9d8a1ebc7678a39154d2ac63b18b66949b149435c49eb93d62932547c901186528c675c881712011db6558832a8a3339bc762876c86571ef40f586951ea23d4c1d983bb06560ff2161c6e300063b6c56e82c30a3126ce62181ea8edb398c31c8e770eda3ae43178c368d171a54345497b95ee2f740c6c7ab0bc61ecc79987bd1e8a3d6c0c6474f920a2bdc36a862f052a30b461b8bd70e9e178a49fc62f1631200631787b685e7396c7628b171cde1b5417942959e5e0a521ceceb10a0a1d444bd826a8287050c518832285433ae41508f511ea60eec3d787b31d9e28e457b8bdd0f7a0a845098f53073a288c4a6832b94e6301a05dc0bb162e2bc419547bb9d8a1db23aec695165d1a2e3dd839c8b271eac61d8aa68aef1fd440045319e5e3b3c51c8af718622f7479987bd0bc6284c76e83b3127225341518abe831b284c0c642a18f5e3b3c3d98a390a6106261468189054114c63dc8af70eb90cae05d8b1b181e1d0c58842959e6630c2148c7a9120a1ecc298418d8b260eca05dc295162e2c6c05d8047119d02ee05d8b1b031a0ab41588ca31395063605d8b1b061a272c17b82ff02a2053c052887505221a2a05dcb17052a2c6c0c68c0f017626e44dd83650bf102ee58b8295132e1fd458d818d181e2b1c05d82b308a60ab4158850f19460ef41b28a4b07de15dc4d9832b140d02ee58d818d061a23dc05280a7017517e64cb893f09bd07ae3de8aa4828707ac2fc814316ad0a56587830d01420be458d8b170fea2a3c15682b119460ef41f7813905292a3e58780a111ed290e362880c8b8b3ccc1fa8a6512321a5454742db9d721db20c6cb1718962c5c16d85c51622063458780a11675164e328894c85b7171458780a1162e2c4456986b716360c345df8c4f0fea2cec47b876705620ab42298b431946144419f89bb06be115c4e185931486127431f8bcf0fea222c16d845493df1b8c2cb8905169d0b6e3fa830d16222b4c28584530e0e24e403d82da8b8b2c5c5de89cb0fea2c3c0508b111636313c1de88f70ece0acc229851107de292c58b87f516222b4c35b8777168e270c4f7895f0cae17e42e281c90eae0d7c5ab4c4f961e028459d8b1c98730ff41d94c319e5e299448c8651129a0ecc21d8c2f8f7a1f0c2b78f3e980f178c3288f3312312ef658d814f02a22c3c0508a5e97673ccc5324b879cde18bc3ce4b7d88e609ba363ce5b0d8d1db63d78ecf0f661db45a7c7b915ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3c31b877d0b922c5c7778e6f041e14bc047830917ea234c1568295120a2bdc20181e30ece0a3c05586dd0a562c2c3cb86490eaa3ae476785e3087208dc1e9825702321bdc1ba8b591365078e7588cb50ec6364c0518ab1081a374c61e8d9b1aaa350436486d511da18e4762890516be2e1c30f87af15ee100c0368b13019a3d8401a8ccb0c6e1df458b8e6f03c61e5c6d486490eaa3ae476785e3046e29241fa84a50d2a28bc1d9867107fa1cb4328826706863d620f1ceb100da2c4c6aa8cb51a821b246c98ab11b36374c36a88ed0ec6028c2068c3d0c723b145af8b870c3e1ebc04786370efa172458b8e6f0a5615142a087d9072e1f6431b8b170d9e2b5c56589f50c6a1bbc5728ae104c62a443f6890b0de2117c137870f1256078a1cbc6490eaa3ae47678a3915ee100c2f18f610efa10e411b83d30662095c1fa86f7094a1a541d983fd0ca23d646218b59158e0dd431389df15b5083e589863700da2c5c58887970d9e083a1a1c751182e2a12197cf351509078e2b88352811f18dc3be85c9162e023c34787d7094a28dc320828f0a6628bc60c85f30a561a6c34f851504c61e84117845504de1f9c3ea855f14a624c4197408f8c6e1df42e48b170d1e1f5c51b84a50c8214cc2df8a2f0be61a6c34f851504c60fac117826f08aa1f9c3ea88470ece260c4bc859d0a5a136c047816f0e0a2b94103893103c50bce5888635162e2b2c36787970c6e1df434787d7032e1454131802b0a221d9c239427981fa175c13c42678daa35046aa8cb504ce193c2fd8699146e196214ac6e3146e2c9213bca8507ea1d72133ce6f0cfd08a63e18236841f29244d78a50832f04ac0898b11162e2b2c28a850b121a2f640cb41eb8c9e1cea036c1eb00da06841b78b1a83d72c4c0f58af1162d07ae114825700da2c4c36b86d9061200cc0f58267163507ae1148eb1196a1d8c6c980a3156210343b58d9b00da2c4c3678c1107e22e1c30f8da91b622c4406684391e5e39bc6aa8d410daa1b246168b630c722c6c0f5856f00da2c4c3678b1106620fa46e9822907a6095c7588d93196a2ac46cd8763014610340368b130d9e304458880cd1b5236c46aa8d410d921b546168b630c721dac1f88b870c3e2f447978e6f1ec2083c3e541eb9ba600d43248b0f0eaa3ae40f542679492139c1848435107e1b1401e899913862c240b687ef072d07ae6338f3f07a63bbc12b8b171d8a07ac3d78ecf0f6628e457b8bdd1ec20caa114cb1304522bc458b422980da2c4c36c86cf16221a3c36b8b0913862c6c114800104ce29243f788ab04ee0a5419e86dd162e14541894295961e289c58b427787aa048421c836b04b2232458b4267813600d4587409b826e026a114cd93196a2ac46cd8763014610340368b130d9e3044758876b07e22e1c30f86d917a23d844c386d713862c6c58481d51cb62c440668da91b6235546a086c90daa30b45b18eef12023ae452487ef11563cbc1148d93196a2ac46cd8763014610340368b130d9e3044758876b07e22e1c30f86d91ec2261c36b89c316122c440668da91b6235546a086c90daa30b45b18eef12023ae452487ef115615bc6e980350c922c3c665826b0ea628e457b82f3162d08a679f85191ea6374c01a8649161e332c13587c1162d083e3e486f683eb1d9c4af41eb958e1fd452481d9839a2d2a0abc4571492152a036c06d1626055c58e82af16360a3c5b48b110f2e09fa0abc06d16260a3c3be8b91133e253c5878b11163602ac29786c502ae299c08c890682af2c5c7588d93196a2ac46cd806d16260a3c3be899f1b5236c46e98b11019a2e3c4808eb9094a1a3c3b180a3081a30f431c8b91161e253c5a98eef1ec22c6c3708ae104fe1e443d08ccb16be2e1c30f84391e5e35540ab8eb11b2632d45588d9b00da2c4c147877d133e36a46d88dd3162203345c789011d721d8c051840d187a18e458d8b91161e253c29780ab0d8a3bbc7b08ccb0c6e1b545af8b870c3e10e47978d550ade07ac1078d41157e1b24324826b0ea628e457b82f308ea2ea409183d703e22d641b841579e7e28fc524851503722afc15781d514ee067c2de83f914e23b14117860f0d021ebc767859b0f6628e44c487b915ee009c5ee8bab0c9e09bc0ab8739000601fc20281f50e6106e618785cd12f2160a036c06d03722c6c5898b1d0efa095c1e983430cf2152458e8339133e2c445d182e103b106e60dc8b1a841f0abc3694033856200ca0dcc06d087208a427388031626083c21c880303722c5a114c06d1d62364c65a8ab11b361d8c051840d0ed635546a086d50d92313411480cd17820fc45c3861f16262c5c13383d304ae09da133c4a5149218dc3be8ac70fea075c5788ac70ece3cfc52486370daa3cbc7588e6f1dde0d6433c88d31d8a374c47686390f5e1ecc13386490eaa3ae47678a3915ee2f747b0832a841f292419f8b1115921e5c31b820e84cf1fd45ae861903da2a62114c06d07a62c445898aff0efa18dc4fa879706b2234c58b8a490ece12945658b5d121a09bc396822909722d1c198838f105a2b6a0c6cacb14921fd430c8457141101b658d806d163a0ce4607818d086a0abc133814d0b1506366aa8cb51a821b246c98ab11b361b546268b1b00da2c7419c8eb10c5e39bc72d876301461dac20687850f3a187c21c8f2f1622) (q (ReplayFast.packedGroup 6 0x3b140d585671b4e36c40348021163a0ce42158bd307aa094a034cd410daa1df44fa86c9185a04ec5d387b70f52077472d8e6f174e355465a86c91b262ac479780211b36068449689c71ba63bbc66588ed0f66240449f8069149204fc1cb41dd88da1ca40ee87970226049453e41dd887e23e4541850b0736270c436886b08d506ae76285290c5e39bc65a87631b26028c558840d0ed6396c3c2879d00da25f40108b1d06721aac2158d9b1aaa3cfc524861915a61fd43958859027e2a641a98ccb03ba08ec20387ad04de3bbc5e987d31a822de436a839b0d920dc44368c4d16ca04ec15e8415174e2fec0d587b71b4e374c6de81e884f7008458d8b11181d094e58e86f7077e0ddc5cb841a84772b4c58e823b057a10545fd81a115e507de0108b17163607dc3cb85290efa0dbc58e81a1125a319a0fbcb1b00422c4458e819f06dd07a679787a90f66396c7378b8f1cc6240473b893f05221d3c59983b882772f043fc83a280432c4c010879700da18dc58b86cf0efa29544fa8acb116629245ae8a05117a1d9a010c021006a2c3a08ec9950d7500860368b130042117a082cd410daa2c0205fcb090fda151a010c06d16260084347897d0efa12941168456810318dc3be89cd0c8100865898081004205fc13f409b8da62c6c1ea8b9707b5020658b806d12ea00840368b130efa2c5c05f808116360cc41e986f7013502fe4be84a5045a129402e897d0d1e22cc31b8a49158e0d2c45f80fb169a1bbc1318ae5152618542a78693134215d432685710b9613ac4c4827b04dd026e1e9833106fa037c12b408180422c4c0368b17147e09fc45f83ea808b3ae44828ecf0ed900865888b1b00da2c4c0108045033e2c5c1f488330f221e845248ac70c520fe45708a0b0bca0c8c05f8989089d01160368021162e25d2010cb11163600841f4806d196a2c4c0228ae915c2008458b88b30ade39bc6c98ab11b361d8c051840d182236a46d88b11019a374c5c78c850ed60fc45c388011dde1e7c66587910f423d8458d8d55158e10f43778a9310f2026c58d83311b262ac46cd8da91b622c440668b8f1cde35540408b1b06620f5448a837d0ded02066a086d50d9219247328e77186e3aec040826b12ae094a04dc35d127e0d0417940219cde364c65a8ab11b361d8c051840d182236a46d88b11019a2c4c0228dd3171e32143b583f1170e20045748eef0eb21d2c57080211e5e1e7c66587910f420b047b0806d1aaa3cfc524809b162e3b1435588b314e22b1c3fa83f90f52187430781ed087e18c44c48a83004e0214137864f03ce13d40be87390b0a0bcc4c2893f05fe24142058aa6815b1d5475c409b8b2e173418784f512ee1612022cb1301361df4022409b80da2c5c3118ac6808b2c4c5e3870902fd0086589879f19961e445e387a1058232d43b18d9301462ac4206876b1b3630441f88b871b5236c458880cd1ec22c6c0368e6f1aaa04742eb86ad0e72243c5b18c85100201145748ae10e963bbc6e986491cca39dc61b893f162e3b1435587af120a026c2b7808106ba067c215844b004202b204dceef15ee3cbc3d986ab1ec23cfc04d8bdd154e1ee47ac85e71eaa3d1479985e31d9e3aec633826a808b011452440ad8662000c16383a9175214dc1eb8aea81032c440668da91b26020204dcc5d0b9a0c3c19189770275020675d809b071501167378d93196a2ac46cd8763014610346088b11019a36a46d88b130f3e332c2eb890f16c6321408e86ad1aaa1ce46e986491cca39dc61b893f0ed60fc45c3880100063cbc5e382c11ec22c6c0368b171d8a1aac45987af120a30041ef84610efa1a440ba861d1dde2bdc0568b11020a0b1c02281f7010207a431140ad9a8214dc42281b11d76025c76781d50159118651f8ac70c46075404b41e9928207a209dc89d13121c0a05fc83305822c5c1ad84610c562a0a022cb110bea0cc40cf8bd317ce112c3698689027602fc0108b97008a099222fc6d70db222fc584409b81363502202ca490c3213da1d2ca49135e2e6a13bcf3304ed094e1e980f701fa094c4ed4397918609aa1aecf2f162e3b1435587a9120a3b3c3d98af70bc617121a0c33108721b2439c8d4101ee03f41ea84788533240458c409d8fb628dc04e406d80da2c6a0d3cc671639023e587879f0a7a2c742948c8905321fd4588880b033e32041ae889e80db2c5c0478b1d16260abc347806d0682069c1e78a588683292458e842f16221b343cb83cf104a1bac1a281a1083629441c68340811f023c58d43758a7a1e7c14c408f9626023c5788b16811f2c4c036808f162e0d0e52489af17360fe450787f5147e1a3c3eb85150a6616f41f5822f04de115425984a1110626544c487750dc22b8424a85e50d52134a14cc5090b760a62179ce6f1b261d5436a8648852b3cd4542823707ea2a920f1c68f0fae14cc3be8637094a28dc32085f307d62c2428a822f00561f542af898517ea00d4587408f852a023c58b81e30bea14bc19889f710fe097c15b83910ff50a5601a8b0e84cf1574410420f835e1c7a0f1cb130d1e01b43eb8533162205c63cb877d0c6a0fac0b8408f962601b43be8637011e0fa458887970d9e2954179408f80da2c4c7b08ec51d6232d43b18d9301462ac46e98b5f081a30f45c3861f1b3635546a086c90daa23b431c87af006a) (ReplayFast.packedGroup 6 0x187c0fc821d03f2396c65a87631b26059c0518d41074210343c28dd3187a2adc758861f16262ba47778f6117a22b845728ccb1e7e3cbc40a8811162e3b1405885410ec208141f58457130e182c3d787b303f63d440228f5281632c3c0098b1315d22b945708dd31d6207e47628b171cb632d43b18d9302ce028c6a083a1081a1e1461e8ab70c3e10e43be84a51dde3d846658f3f1e5e160c2e680b1094a1df40c28583162e2b1c1fb81f7139621bc4388cb9015602a465186c504a213c4028865b03a60574091821f04de0db44488a750c5902c64c381e90f5e02c210ecb171d8a086c3be81f7040a02ac05486c50391086e4c387af03f61ecc7a88f531446011609f83bb01aa29cc480804483f71ebc6658b0f196a07a4058c901154e02c406a41f980262c4c3be84a5067205fc53b81f9161e004c58984a50efa05fc2c18581055e29b453c833908722044432880506060c2c1eb83cb162e1fd40fd819f122e20d459e81230cb610dc2e789ad05a606220fdcb17102a2d1c58941f9962e1fd440283d701ce03d4169859e83930fdc2788b0301e906260e4821f02de2a0a07ac4a5158502566658b0f196a1d8c6c980a3081a03d404a818903f6308a0f9c10105060bba064c711019107ae4fd8b1681ab364c6a083a11b360ed40f5409d9e5e1ebc3d98f3f013a3ae44828ecf01a9025e79787af0f663cfc04b41eb9b261b5447641c183e60702097c8091395025e75c8096812b1d8c6c980a3081a03d45a78188800b364c665828d1b3636c45878cb503d62e3c58a8005025e03f439d405f96360fdc58e8a291606017c04a88fc83d70a346cd8cb51b622e3c58a81fb03d507de57483210c11077645988dc837b095c18484e700661b120d5cb110d9e2c443cb84e282cf028c3b5413f99c2337c32785d90bf9041679f8f2f0e220a8206acaf70bc62f7479987bd12321a2a064ce63120a39dc57b8c371866023a058c2791209027679f8f2f1db63b7456e86ab12720a8c75882da812f3b3c09f8c3b12f501b60d5826280a32bd45ab404986060c02014c5090b8d004e0348013009201a45898b1b00260cc431b83ed040a05d43be852b0f2e2c4425284f11752074c56d8a6700520fa465a87631b26028c558840d1ba630f45af8d9b1aaa01a458d801302ea350436486d511da1e245898205066218dc3be852b0f2e19247328bcd116e0fb401a8b0f162213c45d48b17094a074c3718adb14ce109c3d58c551cb604dc0668da919960cd42b784391e5e3bbc02e87b303363b144828af70f863d8437b869507a20f2c1d983fd0ca23d645328f330bc63b3c75c8ebb1d620f6402881f902010126589810516221e5c10286eb034209fa014c4a516261df4574897113a2035c46f86bc80272c6c034801316260814607836f162206843cb827e802700d401482af00d22c6c58983390c6e081421c8b0f06420124034802916362c4c31b801315d2087421a852f107e162a009c213086a0ce440d83d502420c84157805d062a01b400981a30fee052c10583c901aa22245a0406d87aa182417f82cd16da016c41f83be80931df429584a517560b043cb8bf9030a160c588807f033e323c4a0806d0ce6198c32e812307ae0dac0de825509960744024406d937626e453b8a7f012d00a601a802880bb0c8436e860880532c4c58d8069040a18dc3be852b0f2e2c441608b0f064214bc0b3805d067e0cec19e86c50dba09c40278609065a086c5748029162e02742ef8401158e1fc423384a703ae2eec4a382090b06061444d405d96262c5c578806916362c4c1028cb50ec6364c0518ab1081a374c61e8d9b0c6e1df429587971b5236c458880cd171e2c3c0b380b117ae39945af8789179a22dc7b081dd1cb6315458b84a5084e35043c887a10daa3cfc7978d551dde3b140f48f511ea606e451183bb00ba28ec0648a731d622ea403641e98f5e2a9c55f8b771209077658982050c6e1df4295825707a6299c06f86f7094a048c52586630cd2210c46f8961144216843f58b1682cf2c4c10286370efa14ac3cb8b110a5e0c8421a883f18921d1436e804f0c12100426481670e7d02fe4598a3f017d06ae3f8854a80db1a346138f2f18762bdc5ee87ab0f66374c6658b0f0b260cac1dc806d0ea5069e2b887b1165105d619883ed10fd04fe79f8edb15ba1aac488853082770cfc4fe41058bc22c72058cd5502090276589853302e9023e3d585e30f6609da040cc1d15a101b607e83d880d32c4c010c06d00d202740478b17010227d403680690b9218dc3be83cf0f2e008458e8b1b068a02c42a4898d115e057c47c8a6081632c5c01080810a52069a047c0b1163601a458b8081079e008458e808f068d02c60348b170102008458e8b1b079e0d140d181a510fe0f742c883db029a068429487970efa023c496829717ea0e241428594811f0f74540408180da2c5c010806916222c6c047813b0efa15244b687f5149202c45718ae70e2e020458e40b180da2c5c0108069163a2c4458d808f02761df44c6896d0a921fd452486bb01621c5c040c4c1010227c209dcb111636008458e831b172e162a047cb1b162e01a40108b1d18ce023a034c63700da2c5c3558021163a10ac7378d93196a2ac46cd8763014610343b58d5516360ce40fb8e5b0c5e25f43c2879d1ec209ec3cb87830a52))) (q (q (ReplayFast.packedGroup 6 0x22fc1eb8b791072074c3e9864e80b31df4252897d07ae2de402c88f1021a2ed206ac4a512fa1df411683d716f201644d6865d0fa623cc1f5875903b606c430140c987de0cc426e4095808a004c4cd80131626011404a8331163a0abc21c83ef094a1df41b781a50a4232e4278865b0246201c3fd837f0c4902560098045078a025458b409987de04d431b86a112b90256022801307de0cc42788d4116262bc47778dd31d8a035c07a863b0efa129432d812303a63cbc022856f1d62396c65a87631b26059c05183a1081a1e1461e8ab70c3e004c1988095013205440a782b7020a3d8456387f51cde2c3c40e8439199618bc402860917ea16741928a5d16f2212c0b5817b0c9e096422a86e3043e03544d1836d030e032400383ad15ca2b84531870d09d504163be820516a2072207ac04500260fbc1de40d7808a004c1f7833109e2004c0228b130efa026406b863b012a134407a817e820308140fb812e81af0fbc1de4099812a2c4c3be804500260fbc1988b0f051e2d4c0558099029e18ec15b84f101ad0266009804507de0ef204acec51ec23ac472d8cb50ec6364c0b380a31a820e8420687851ba630f455b861f16262bc4777877d094a10e4022801307de0cc46658b0f0ade3cbc5ef88051972137427883cb07a2074c32d8151029e048c15b8865130a211c12c8099074e0db453987a90f660254022833100260fbc2788b130efa129465c865b024610e41b68b0f0dba09141c14095812a0c8419289870202241406a8af712021f0c75c8ecf0bc63ccc54289190ca210ec1d9838307020ff43fd8c350839011658d8045020a303c1b781a110f62c5a082c0350089039e29e877d06ca2dfc2998422818715dc58b409d9d623ae458e81850b262ba4777409590260bd202fc33917f5011658d8013008a025402f4097855e0b3c5fa4095963a05242c5405f8026011402f8b1301271df44be84a5045a2c7419c82af052e20144a083d716f212043e988f311b620e408f81d30cba05f459b405f808a2c74009805f0292162a02fc05f008a2c7400980930292162a049cb171d62011458e8dd30026303c6d38095187a396c6a08005148a398c5878b130efa129465a87631b26059c2a98ab70c3e0ce4157829712823d8440283d71d8a039c4098865013a3bbc4c280970abe10cc1fb820510de02bc58185830cb6074c32e81b502ba270c2678092813b011458e8013067220141eb8f610fea3ac46e98c0f1b4e025461e8e5b1a8200145228cb50ec6364c0b38553156e187c157829712822c3c5898813102221947778985018621c4480809c818712942af877d0b3e27f450386150b960fac1bd88df0b061f8413784850186173a073cb1d067220141eb8f610efa12941b781a1055e303c0b18901012e3bbc4b8854901ea039c3ab81c680bf3ac465a87631b26059c72d80451ba6154c0098c0f1b4e025461e8ab70c3e35040028b0f16261df458e8339055e0a5c082820500bd04167378901162e3d844a08ec5031204144098eee83132c7419c880507ae3d846078b11055e058c7378901020a3bbc4b88549110e23140f44049863a01220b1c80507ae1df41fb8321040a2c0c06bcbab01e902767628096808b2c6c58b8b13008a22fc252877d059616f2040c53301f501664be83d716f2074c32e87d30e5d011658780131626016421a8045051e15242a285410102089c074852f0f260b440268b170fea05240b18a49097e1874342875b0305020658b8b13008a15145a3404580b2004c1068b0f1626011458b8af1029210d407486dd06be21cc304835b0d0a239a022c04516262bf458840599d6201145878b1319963cfc72d8f2f196a1d8c6c98167014635041d08f611b3610343c28b171d8a2bc477781f9162236a460880cd1b622adc30f805902fe02045898059040902064c387af013a24045b1873b01ee09e407e808080b33ac472d8cb50ec6364c0b380a31a820e8420687851b3607e46088ab70c3e36a46d88b11019a2c3c5898b1715e23bbc7628f61008a332c79f8f2f01ae3ac472d8cb50ec6364c0b380a31a820e8420687851b3607e46088ab70c3e004c5888b0f019a36a45898b1715e23bbc56387f51d8a3d843be84a5008a332c79f8f2f0642374c0028e63148a1ebc3d98059013a31545eb873b19c2337c2eb85d113de18dc52481d681af261c3d780d7013a24045b1873b19c2337c07b82790ba20a8c56840d780262c5c56387f516262bc43be84a508720ce40cf8c8f055e07545fa8805130a0c0c18583d70796160c2c08835167a048c32d84370b9e26b416988d10311016606b877d06720abc0978bab00b207220fccb13162e1fd40fc85450a82055a0fccb13008a2bf20c2ceb11d72061458b41e98efa12942c080f501ce20e4308857b02de1c520c2caf11dde1eea022c013161e2c4c0228b170fea0d8c1ea814915d20ef44028873067a122436e86850eb501165878b1315d23bbc5708ae51ba601144be89851d622fd472d8cb50ec6364c0b380a31a820e842068785187a2adc30f8f6119963cfc0098f2f055e0ab41588b171d8a328c4e5821a808b2c4c3be84a5008a22fc16585bd162d02c658b88b311d61d9c44840459cb632d43b18d9302ce028c6a083a1081a1e146e98c3d156e2c3c0098b1315d23bbc7b08ae115ca332c79f8f2f1d62) (ReplayFast.packedGroup 6 0x5540ac806b0471043637c8b56820b12942c041018c6e2b8457287790fd62f0c1048a9d161e02f40fb8b750f22009c11a84a50b0d03fe58d836e81fb2c6c19c80331626035c1b78ae915ca29dc5368ae1055e10a407e896b162e05fc10180f9068603de5008c49064201745d5825104d203da07ec03316262c6c1b78b1101ce2c5a07ccb0f11321e7c11040f78bee2a7206bc0d700662c4c3bc85d481eb20e442b826281db20e413189c3167d039e3eb868f0c6614545ff8b0881c32c4428587250e31035e58d836e81a72b4c30c879711c1032e52487f51736183c19f87330ab102fe210841080ff13b428d40759582203c13740658ea628f2027cc591471012676287ae806701245898033163615441a2848d0041012603a8049119e2c5a024c0bf162e06cc4a08b1b00ca0d341a7833f162601d429e80130f3e080c0278013017e06cc4a0807f162e019419f820300ea2c4c3cf853d0066012464480c9101609bc30785a8809f01744cb8a4906ea2e6c4d3404996360d34297883f01da06cc1a6834f04260abc217852f0dba271427f8049009e100441a84a708fe2d6a05fcb1719022c6c032834d069e0cfc58980750a7a004c3cf8203017e01744cb8375074a269a05fcb1719022ba440c89910b1a231c29f846510d2208a03fcb1716220f3c00940659626004c44f8b170686035c58b8abb0026227c4d78941163600cc589807510fe0f9c05f879f04060fec29e842f157617bc0328c830296063c0e7878d16de2d6a032c4490886227c10982af00260c8406582af06422eac55d842f00063264453878d00fe01945ad8249106a0c0c63f40cb84de2b140658b17083e2644463858d103211942bc87dc81970c54304805d106a2c9c06980cb0492082c11c819500c9035e44f8b1300ea2c44367887b162d01d603a8b1b01c22c3c06b889f069e0d3436e81b31282004c58b87f50ece292443b8685099901d658d803301c2052458780d7113e0d3c1a686dd0366084c157842f1626004c10283f71082293c07683c1060601d441a8b17079e2c4203acb5b00ea0b442538165167903865878b1b01ae227c1a7834d0dba06cc0198213055e10bc5898069064208144208a4f0606039c297844308922c1441f804f01da0384200883501fe129c45d8b5a81cf2c5c58883cf0025035e01982af161e2c4c0098b1701ae2bc41a1871d1635035e58b8b1b0066084c157842f161e2c4c00980690642035c5898af1162d035e1d582f5062a02a405584ff157621fc58683f307ce035c2218b49164e2d6c10581c1044601e408d811516560924132819501f1035e4d78b1101ae152c3e681ef1511035e36688550355035634c85fb0c6e0d5a064cb0f1322228205fca4b1735025651b855f098e1f344d6403396360dbc5898b1700262bc415781e28027004c002803317722c7202cc6310642257a003c3b1000e0c3a022c5ef143a285c2f7403d901a0cc458d4033800a00cc02c804500262c6c5dc8b130a7a00f445f8b17132e1fd456388b30db622442878081096e14ec40a886713c60cfc0ee862311d21d345bf403d808a004c0028033163605240de803d16261df4090843907c2095c1b4830902da225c273833f0a7a0f145c18873162e265c3fa8ac7039a222c316882f10561a5a019c059008a00140098b17101a2c4c29e877d06ca00cc45f80e680b32c5c0028013008a01643768a4b078a2d8458d835f17060f8409089970fea2b1c0e6848907f213342588b1315d22b840f688d3119a23440db843904ae0d643be836916ea2864261405980b20114002801316262c5c1b2877d17a214f419f84a5158e00cc49a88b3117e127c165829b0bf22154305403396362b1c3fa899707a62134252843904ae0c240198ca311ca21cc1c381cd0912133425881ed11a61454272851680b3004c4068004808b2c6c0098005008a0cc41e98804808b2c4c3be84a5162e011416588bf0b79011600980051626011402c8bb9161e095c1848033012a0cec19e86dd19460cfc58b8ac70fea0f4c4e5876706b221cc4698b43039a1b5c36c89c312bd0256002801307a62012049c6d911a21ba202ccaf1162d0116589877d094a0014009880d16360cfc1988045059602fc58b404580262c4c002880d16360cc4587833d109a1b745c5833f17722f445708ae90efa12941ac81010812182458b88d302a218c43fa8ac70c4e03641de8873017a09843ad8313047a050409e8a57105615fc55c816f08ba0642002c04500b2004c00288b516222c4c3cc8b130a7a2c74157877d0666254c0af863b0959023e5888acb0a2a065c5be4059806a0012023cf2f0a09001658d80450026266c0028b13012a004c0494005802601141e28b17008a004c1f78005008e0ab41588ca30779011e5898439012a004c252897d0efa08b402283ef06622c3c0478b13012a004c0228331019218ec02c80c90c762f44023833107d2075406a880480b30164402408f962214bc27883bd090226b465181230ff618941c1400596262bc477780950d563d8421c862f0026011c7378e5b196a1d8c6c98167014635041d0840d0f0a1e746cd84a512fa1df411680450662332c587856f1e5e0014589877d15ad00165888da9182203341f48ec5174e1edc6e98005120224fc4828af7011e3b3c75d8c1317ae1cec07b80fd08f2)) (q (ReplayFast.packedGroup 6 0x11bc0b08eb10c5e39bc72d8cb50ec62fb43a0876b0282034c20c87850f3a187c0238f3f119e332c34785150daa0d846a08a491ec22b8457286c31e5e3bbc09c859b1312374c61e8987005a12941b087791ea23d4c2e6830f14421e4411f869b08b61cf45c6402d957e3ae44808817076a338466f864f0bb200b40b18683151502766aa86c90f4a261c02487b31ba6205c480809d1d723d4c027813f15ee19f45ee826b0ea60caa069c68f08de14541b086c30ef21e5c5d0891301a6058c604845702522c220b1c54107d6115c094c9c3137d011e07f856f00a62c4c002877900662c740a08ae515c20d8431b815d094a11bc0b08eb1196a1d8c5f687410ed61b546a08f61013218bc7378eef1cb610643c28dd30f3a30f430f898702c600cc58e8b13000a1de4252846f02c23ac465a8bed0ec6106461e89870c5e39bc72d87410ed61e143ce861f0ade233c665868f0a2a0d8431b815d0daa350476280471622089c56384a519c2337c327813f0d4e17642ed81a7152a24c43868a83040202140944047920a0ed457b8817151e011a0b1cd550d92205c4808eb9009e2bdc0238ec51d9d058645f82cb161104162fa810482bb129476d8edd0dc624bc49b869d0966225426985d3034d0506589803301fe00140a08b1702ba2c7456387f507aa292434786c306622e542a084570df618540ac844482bb2c7434786c3147e1bec4dc85ac82b319145044141962600cc07f8005162e045e347811d022d04162978104822f2c743618779094a18dc23786fb0a2a26e422b82d507d613b454d8a950ede16044bc81a681f70d8c0a480fb0156045c36e40fb8eb60ef204cc053162e01de58788ce80eb214c295405380662c7458980ff000a014c03a83210f2e1b0c3bc8ba10c1101d60198b1301fe00140298b0f163a01dc1ea817501322b945708075162d01de587853d0ef21b0c3cc836110c22e843048b170c620afc6048513159601dc25a88cd14ea1ae203ac61915922c3c3cc853d0d86144c6448a6b00ea16cc06987210e4e1fac0138a410b41026629e8779159e096c321847703d5014e58980ff000a00cc0a080fb028200cc58e8b1300a60f5404c81f7189202a4055805d0d8a0adc3fd82930ded026658b8033163a2c4c07f800500a602643618b950a8a150422b8a3f0df503ee58e887d051e07dc3bc84a50596126c58b8b1d0d8603ea04cc3d5066227a2029cb171d6232d43b181411ba62fb43808e5b083230f455b861f0daa35040198b1301fe0014252805302aa35543648817148a01247318b1d08de3cfc7b08035199618dc6d48b110d861de47978eef01322b9457081f7040a2e843c881b9157e2a9c75c8c550cfa09e4762890482ab2c7423786370d861de458b83f7013207dc05480ab17421b1433a81f10cb9026658e8a8d13a22eda029c033163a2c4c07f800502823d847588cb50ec6374c5f687011cb6106461e8ab70c3e00d466586370daa12946a08da916221b0c3bc8eef07da15bc1988335026e2c5c0298d550d92205c7318a45049e2b9457089e903e20f441e5865d17521a7c3578ec5120a2bdc0238ecf1d7231540f9867c80a70c841138053155a0a7404c4151942a26a20a7c3ed066221fa0a0cb13161e14f407f800500662c743cf89a4827b2a5c519822a825f14bc09a822716160b44026816108d103de36280f6823f1b0c29c8b0e8237120c4314105866227dc1ea8121087221fc12f82b70ff60de43234101963a2b1c4d78a9f1166189a07fcb1300662c7458b868f0fae14cc0b8810500662c745898b170fae03fc08083eb17c90406588868f163a1f5c29986370efa129429582c10202043408d8aa10bfe27b4334850108e2145445684ed010a1094207411b804214bc2fa814907b60c7c0b482d0821b26745178675004104160198b1d162603fc58b86370efa0814295810501ae0402082cb1300662c7431b877d0a561e443d0877d0c6e1294517869f146e13842f980d5162e172458e868f0fae14542998b09045e00ac47a87d50fce21bc2af80bd1262294a080cb1d158e26bc31b877d0d1e1f5c2998a3f0b7a292428a822f07f2189c33989d506ad035e19083ed01ad03fe0198b1d006a2c3a07acb0f0c6e1df406a84bb06ea16d44cb80f508aa1f9c44185010be619b41ab40f5961e14f425d87d7132e149c28780f481fb3d8414a40d78c1221fc05480ab161502fe58888cd05e21452036c5250f0e26344098543066e115447d8569174a1fb423d8263149a06d429b406b88ae01b2032c5e30b120192019c06b00662c4c06b8361162e183405f8a770136183c53840bf8da20ce458d40758d6e1c8c308897280d700cc589877901ae2c6c19c8b1701fe2f4453c8a7700d6075403a82af0fe602fc2258a710b7a233c52484ed045e2c3c22a80fd130a21941438885064e1a045d040fd894a160205fc03301ae2c4c58d8b1700ea03fc5888c0900d6075453b868f0d7101d607f8b1302fd01ae58980d701fe2ba40198b1b162e03f419c8075055e10a43f980bf12d6112431b806b130a2fd44e08b0e80eb03fc58980330ef22c4410286370f2e14aa035c17f067218dc3bc8429055e2ba45368a7714f221f408284f3020203e403a826f03ee000c2508b750b0e0b040ae810d17ea0c2c18a8c4910fe228c02e83e704a214745938aed05ae) (ReplayFast.packedGroup 6 0x2fb43a0876b16262c5c010868f02362c7406984190f0a1e743bc846f094a0584758861f0a2a3d8408b8ae515c21b546a08af11dde3cbc4678ccb14921fd400281a1115602746e98c3d130e01440168b170fea292445584a516261a3c0108779000a0684087854109da0d4411780490182115447d823104de25e43c8856b1212009c41d846280a3098c02888c90f8e0cc43278f3f076a28c455f40518d1e2c7423785150c6e129408d8ac70ef2115c13186ef08b223245a287c7152a01445aa869b0d3e099c2b8404796262c5c010802d0d1e046c58e88cf161e2924002804700a628fc28a806b010e0cec36e8913062501ae589804710222c7458b800500421a3c08d80530b7a09cc1ea83bf086a20fa029c3d5066227dc1ed887f00fa0e441be82b70ff6135c41f812304e6153c4e14047962e2c74563802d16262bc4010868f0236233c5878a490fea002c0028053147e145402c804680b712fc11787ad01bd014e347811b07aa2c744678b0f06622b1c52487f5034216444fb887f077e0e441be807d09ae0adc09187fb08621b7428a81f48093008458987790c95002e58d8b13162200b458b80490f2e008430682af0d6632d43b18da700161de43178e6f000a068472d80531a8228045f686370daa3cbc3a08c41016e295421483390f0a2adc5d389b70f6e03840368eef00d63d84762805b0b4a1b3448989c30dc6165c33283d709e220141c68d551e7e1b2414886070531016e3478779012a042c02d8ad6812b204428a8bff138501ae31b8b1103420ce41578429136e038430687790f2e295422a87671362125c47d405b83aa29dc35c405396262c440168b1700921e5c29480210c1a0abc3598cb50ec6369c00587790c5e39bc00281a11cb6014c40988111dde3d844ec87f515a6292430c86cd0a16270c42a848314aa3cbc489842906720f542cb86e31d8a21fc4028dd318ee2ac42a9817f016e1e742d28ba7071a1edc79f87ad052205144c380971d61014e5898b11005a2c5c024879700421de400281a10fea195c2b4833907aa214c52a876680932c6c58e8b13005a2c5c3478b47162200840738331159600140d08a490c321b3422b80d313420f541d684d70246111413e8515168a11640a24047833610d436e8608806717b42a7402d805a008443e8b13040900b658d802116261de40168005040a18dc5ce402d80422c4c3bc8dd3162e00cc777802d1e5e2c7475880050342396c65a8763040a2e4c5728ae11ec2011c5888da9009200cc58b8b13040a0f540a78c4900a60174156833b0ff60a4c43f4053963a2b1c58980210ef22e4c5708ae5000a0684587878b0a721e7c23b885d119a1fc431389fd04c22a54307867b01f2054445440499a822fb42528a8b006a1b5420c87010f222c3c6658c3d156e187c0298f3f037205546aa86c9102e398c5228049157e2a9c75c8c030cfa09e4762890480a70cd42b2807d00b9011e5898779040a267a019cb1d162e2bc4589402d806600b45894033962600cc58b8b1d000a06840108205172a2b944d7813d0b4e2b1c08d88d3119a09c408f81f700b603da019c021029e2802010cb17000a0684589802100662c442a4879704fd00ce0108b13000a067c5788b1c80430014019819f1622004c1e7803316360d1400282af033e2c44589879700260684294868f17ea26140238021091a12943be827f0a820252023c20504fd00ce5898013000a068458e80330fae05c2019c0051622066c58980330042004c58e83430fae011c0298033163a004c07a8b1280a72c6c0a4848d063e04bc1ed4047894a1df451b863709c20434606852a80670014588819b1626004c0d08033008e2c7456389af04060c843eb85bd14921fd41d2854111a208bc1fc845504de0374313805d139e12841568be0808f011c01980d71635011e0198321000a2c440cd8b1300261724252877d146e035431b805d040a0ab45d580af098a158c4c54033963a00d45874005800a2c6a016cb1d15e22c5a002cb13000a00cc58e8af1162d001658b802d14922c4c3478033163a03fc0028047147e1454041805300d615044b240838fea2b1c1ea8a49039a2aac09084d680a72c4c029868f00662c740238a3f168e3cfc01681411ec22b8457280990c5e39bc07f80050ef23cbc7778cb50ec612940b08eb11ba6020c6aa8ab113d61c0461e879d130e187c02480a900662c7458980ff000a1de40298047147e12940b08eb10c5e39bc65a87631ba602640a0802d0d1e2d1c0418ab10e021e7430f8d5513d630f44c380490daa3cfc4678ccb1ec22b8457286c31e5e3bbc1478ba10f2206e455f8aa71d72240440b873904f23b1448240a992261b8c04e8aa71d8a241204ec4a50ef23d447a98c5d0b9a165c50f84f30afe294c39e823e81071fd44678a490ef204e447380fb04e602a415880831386244c07182fb166a08c2023c033163a2b1c07f802d07aa2c4c34780050d860cc40238619013a00b40828098813b1b3422b818d075a135c091854f04fa14545a28372808f00b404c8105162100b658b8033163a2c4c07f80050ef2014c252846f02c23ac465a876317da1d043b586370daa0d846a081411ec22b84572862f1cde3cbc7778e5b119e057466580d3162236a420c80470f0a3cfc3ce861f013a00cc58e8b1301fe00143bc8053094a)))) (q (q (ReplayFast.packedGroup 6 0x95c19886f706fa037a004c049000a2c6c1e98b1700162c3c4cb805b00fa2c740058b0f00122c5c4cb86c3158e1fd419f8a4910c22a7425d80f10e5a2b84022405b900a214c37b8a4b0f3e0dd425d810c809301f458e86c3162e01d4002830916362fd415985a71492095c1e98ac70fea012425984b902922694340805a809301f458e86c3162e01d4002830916362fd415985a7009218dc36a800b149232d45588d5504ae0f4c79782b11d8a022479f8eb1158e1de4777876309f602ac1df8c251a82374c4cf89a514f61b24380881708321e443d08ae10f4a2e1c31c80b70f6604e43b389890dba0c3c03787b906d6035416283b31db6047a0a4c075000a0c2458d8bf50566022458b833d0dba0c4a09ccb1700161fd40a440ab801601d40028b1b01122c5c19e86dd0ece166a024c00516360f4c03a830917ea0ac41598089162e2b1c00587f50272053c65180ab10e601243b381499106242c22a410d8e5a10b2062ca49162e2c3c06285b50f3e012a062cb17161e265c086407d963601d458b800518ce2c3c6258c0f00162c5c58d81d50d8614e203ac743162231ec6078b1a80172c4c0c7800b00ea00141028c67161e18dc5c0400b800a2c6c00583dd0a921de403a818f162e1544062863700fa002a062cb1113b21b3430c8ad3159e1adc3cb81490e3611dc42e87f10df901f603a87790a92063c5f88b93030e2e041cc807d0d7e1b0458780050aa22c6c0bd8b17055e06540628151069a093413486870d021ccc43b4151962e2cfc52d400b831e15243bc80750c6e2b3c588818717261afc005807c80532c5c002820518ce186c318802881932c5c587879f0191021e58b8b0f0a7a2daa03ac0051636021c1ee818f162e05446338679161e0a3c6258b130ef21e7c19c8075181d05465898087031e054431d8aae82a32c6c0c7808715d2324c588833902c9021e5898637031e2c6c00281510cf2319c587828f0f0e32cc58889c1181d002e58b800b010d05465898ae902a106561578c1482a3063c3a18b11140201f658d800506720f4c0a8825708520dac037807c83232c5c452418f831e2c4a086cb17024e04320c7c18f161e2c743bc86c30c6e271a0c7cb1d18f60c840028b17163e0acc2d3800516360f4c044805d067a2be4037838e8313062458b8b0f119d062602880a11675055658986371ba605543c58cca81ff028459d40e781c603fc073405180a21d0c588405196362c4c02886c3181d0596451814d02c901460288b13161e1e7c2aa8a8a830f2eb458941158826084403d842f022901460288b130c6e1ddc49686c3181d06163888ad918d501461aa805081b73b6c76e86e3125e24dc06d84a31476069a08ac8fd022a071437f416598922e8a028c051162d026e6aa816480a32c4c3c887f5150e1a04409898d0ad2026c3d08c0f0fea26345248b1315d2175446388910b421dec028409b9626026c409898d14920d840b48c0e82f72c6c1a7856c821f2b9c087417596262ba4610406580ca2c5a0b8cb130c6e1ddc0cc82f68183030414f8c2682d32c5c3fa8881097211bc563816882db231c0b641458c62263418840b3928a18bc0598987120a05120b7cb1713121cda0b6c8d311ed05ae3fa8ac7149228ac0b4c51512bd05460a88b1a82cf2c6c1e683e50ded00b60168b1a82cb35044f941559b522c440aa853482c7038c11b40db89461a7447780da82c331bc08940db8946036a043c08714b505763ca850282ab302c6aa8d410daa31bc60f41538c5e3ac4614839c82a30ce457c414f9636290c002402d87da00b208fc905023d008e01182d0828b2bdc6138144828302dc76789050f66178c1ff813d9766050409e856f1e7d05263bc8b06828b3b3c2f18403028104f61fa813c8283310c3de80d507660ff409fc0e301ce045c49d411f95ee047c1fe413d81aa038c61c412f965a038a094caf7023f2f740714117846e3cba089c7b50a6a311c58a40f7920a013c35580f6821f263c35d410d822616c2084c98d1125041631780ae81f739bc61580fa80532c3c2dd8028818320c43c040a98152247c06040ad9cde02b207fc56f1e7e24ea07dc62f0ac103e63178c2681ef3ac4613403384820974019400d801a27e207acc0b17c6054a073cf5b1079038e7ac883c81c339945e640d79ec2284a06acf610d29034e3db87ae81831e8c3d740b78c3e1eba057c7b70f5102a63d187aa813b1b7c75d408f811e2c5a040c0811639017e02f8b1c8127024c58e4099958e260204bc5f11625025615789c8811300442d1408782120222041c3f1170d01fe5af8b8680fb2c6c57c82e1174501b61f58b3080d72c745488abd0dc9014e1e18318808f1f5c0fe4033888e259c4b1402d96162e7a010c2c103cd002e3c384a512e201fa002c0050016067c0238b1700422c4c0168005163a2c6c3478361023601dc0418b1d0066145458d836107aa29240e6811b0c1e0f1402983db00fa18ec351814d056e2c7456387f510fe0e443fd883f0dba09cc3b384570e92222c38289a115c22b94028c23d09d5012643981cd077d011e58d80050016067c58e8b130d1e2c5c3fa80210ef200140d08047022e129431b846f15c22b9428a805110222f7c4e183eb09da08bc024881f12f2209c5d4865d04de1a6c2b8802716450146016862f1cde396c65a8763008e) (q (ReplayFast.packedGroup 6 0x164023827504a221d203cc00300862cea039cb170fea0242022c2af00060c3402183e900b226bc589817f162e2b1c02286370ebe292462280ff161e1e7c26c404580060abc02c8043001e000c1578029008a10bc0cf80e9011213541b3887504be122c0e88bee801f003c008805680872c5c4638b1315d2000c02c817f014a0344186807b0c0a1f4429980430c6e274202cc07300b22c3c589817f0f3e238c29540738c6e2c4a02ccb17002601644638b1315d205fc1aa81d50212279c299857d0dc1016600980a11675012658b8073163a0ce402487fd12a62c440d081a500b2252c4ac88af012e25a40448747161e328c168825909d212a202ccb1d00e60ce44a981a500922c443fe8b17013210ac3fa88131626016c25580c3161e02841aa80a701121d1c18689bd1492008c12a8079187e0162053cb110fea263440981ff124a24845718ae717d21dcc3c7863702bd01ce58e82ae80b7152458940518a662c7201fc42f055e250464789b716210056589803f163a2ba400a8b0f00e629a201fc0bb00a20ce401f80bb0342143201fc015161e1e7c31b81c3162e21ec0cf889e802b016c04280bb0142029c58e80510422005418682af0a4626f4217807b17de00fc58b8b110a2200e4582825f03420324000839e8073053401c80cf136900560538b1d0196005405d805b010a028406f8caf107e162a06fc0a7163a0aba065cb170a9207fa040c8bf0101029e5788b1680e701cc4638b1680e701cc0d088cb0c0101ce05d807300b605dc05388c7162d029e58e8b1700a2232c45788c5007e2154588879715f501ce0398b0f0f3e25644ad87c50ab62acc58b4073961e1e7c4ad8951119602ec0d080cb163a014405382750d962c4403940a7814e02ec587879f12b2256c4a88643096a0e642b983ae814f2acc58b407384222c74587842f113e029c039834d075e2c1441f887518f9032e4638b1680b7016c58b8af116390186090839480b7162c31d80610f2e05d42c580bb00a2016c41f801500020ce45cb80610f2e254c02482970342250442d85570bb901860308099162d018603088cb0f3501861f18b1100c1029e0cf8211061a227c21780a700e613fa030cb170176014401f88af0f3500fe050821100c20c3401f4061861a0182053c0a70072084403d85c28193005461a40a58f9e2ba40688c5680632c745748031163901ce58e80730576029465781bf03a2105a05dcb13000602ec58e40c795222c72062c8c7163900c64638836801706840cf800a802b03140648011002a031458e84ff162600c4063819f022903260018b1c818f004400a8b1d09fe21fc12380c707da2c5c1e78b10818f2c5c58e82b9163a031c0088015163a13fc43f8a4b052e25044c688af0196004400a8b1d09fe21fc52583dd10a62d8414b8941048e0004064844b16221a3c3cb8adf1235032e20389270de500c658b80308193004400a8b1d09fe005c2208813115e21fc52587f5052e250443b860f03c900c60088015018a2c7427f8b1310fe005c00081a911fa10d44a081a116e600c460d80c9019500c600080c50022005458e84ff162621fc4a080df1622292c5898ae715c60f5c516880510a61e5c48e892d0192101c4c6850b0e32243439a8193006207840d789491285037e58882b51496005c3cb83cf063e0e242ca825901be2c443cb8813131a2b9c571850b121a1c644a4885081bf101c48d8a6f0395032e36688548193292c5888797123a0fb452385070d9a18645f5850b0bd103165748b1280f301e417482d8817b292458784bb0f3e264c2574069801201a205dcaf1162d00a6014800881672b2c58b40ab851a355436a8160811309443a3408795d22c4a03ec63716b901d614683c51a8101be7378e5b0f3a02ca02fc05f1815019e637805f9162332a02dc42b02f1011618682dc80270024009402981762c4a001c00500060024014862100d100a62cc80048017267c588400380160114589805b0012021c00980030b9200a202dc05b055d00a600480690052001458d817b07ba004c4d78309182a0d3412682490ffe18dc586887f077e0a2c0d58289033e056a02dc00b000a016c0048b170016231c0028309002626bc563800900262c5c3fa8a4900ce301202dcc67006a2c3a014c00502f600a2005c0451626002a014cb1b000a2e5c5f9400b801201a40048b1700260f3c588819f1636001444f800b069a0d3c0ca80868017002458b8013079e2c440cf8b1b000a002c640889f01960cfc1a6834f032206540648028809310ac02f40458b320012005c005051e152433c4009801600245878049008a2c4a004c0090a7a2c4a005cb13001215040248b1d0a8a115c002825700ea0a3c58b8ac70fea1d9c1ac82b308a6116405e8a49153a002c24784b302710126004828f00ea19e4002400980122c4a005c00516360f4c5248b170fea0762004cb1b000a2c5c03e8b1d158e1b0c00488b315460c1c1e98853101a0f1c005804500fa2c740048b17000a2c6c08083d3116601d456386c315460c1c429880d078e002c27c87790fea0c2412b808917ea081c06f82c9056205f4555836b184a048c08c85370dba1d9c590400b962e22cc5638b0f010e0aac49e4009801201f40228b1700162c3c4cb8a4909761cb4062404580ea00141848b1716362fd415985a707a6) (ReplayFast.packedGroup 6 0xd4665406d800201b2028c00100a1058e000844c81cb00040724151800205420a0c00102810246000809080b3000402c40678002019a018c00100610206000808081670004059406f800201ba0b0c00102e1057e000816c80d7000403540fd800203f2080c0010201056e00081a4811f000404740938002024a058c00101622c720abc00102ae2c720acc001031a2c720aac001032d037600080dc829f00040c8414b8002061a0a2c00102fd050e000817c81b3000406c413f800205ea09ec001176904ee00081768273000410c4127800206d2092c00102e90486000816e823f00042db411b8002189a05cc001017104560008160821f00040af410d8002056a084c001024d03fe000882881ef000410b40f5800200d2079c001021903b600080fe81bf000406f40cf8002033a065c0010195039e00089aa818b000406240d58002298c58e40c980020322063c001092502fe00080be817b000457740bb8002031a054c0010175029e00080a6814b000405240998002026204bc001012d02760008a02810f0004043408b956e2ec402240499d8a0122039c0a9016d01963be8a2e80b709ac1db40498c5e03da014cc13013a00a2023cc430f7a04fc021403f9cde396c317894501f5003e5d9822902c6010a005c32f01c5000e0328b1680032c6c589800300020124409800f000600040db80a110260abc4de8b170c621fd42b4833900022c4c087842f00b60abc0a7803f0015003e58784bb149202f43f4888f1119002e09c81a100162c443bf865280030abc001830d17ea2c3c1578003001e04544a080470002067c08f400194922c4c3338b110c320aa409880010fde022c0ca813a80bf18dc6aa80f512de017a036c179090e0fac341827e80a3002458887f514920354048815115de01cc25e84b900a201b206ac4cd0122054457780d480db098c58780a112fa0fac277806d04fe23fc04282c101e613f206ac0d51aaa01cc4be868f01da0fac02884ef00da09b447f40d580e6332c6378d4102420e52069cf2f176630bc073804280ef29240d840658d56317a022cb171d8a02ba014cecf00c9002606a8009162e2c4c347811a80132c5c58d80290012034c03b80a1008a05340a58a5e808b04240048b13163600a406a807701420f543478a49008a03fc0928b1b00520f541df412586620662084c00900ee028448940fb8ac203da069c029002a2c6a057c0af01a61aac2d540db9cde03ec61580f681af1ee409240458fea11345248b1302f202440b2861506620562014cb130c6e1ddc0aa8c7716222c6c0c98b13005218dc3bb815518ee18bc7378dd31aaa350417586d5141a1c043ce8419187a12441b08009175e06cc0c78b9101ae280c04c8791161e321477780a1061a2c5c76280db020a280479787b30212244c07f813d0c5e0024737856118d6251475880451cb504f64828af7027a178c7678145162e042407f8b130012028405280990eee18dc0a181a702f505167588c27128a396c0a284a50b3605ac416856a82ab035402d8009051e0c3417c8b170c6205520b4c3d30ded05565898361149204240aa89c302e628ac086415582d22c7205bceb11d8a02da033cd410c6e019a0a4cb111b522352097c2ad011104ae0cd812a825b3cfc1c9412b8d6a0672094c6610932278438940718c1e1fd4508855900e22682092c12f0085015e3d98124808f0ce40a480030092068c0cf8b11008e1a9458780a11675011e001830d055e011c02b411f8006003400182af085e003c08f41258f7204a402140db866e036a019c243049600ca06bc02902a903560c480088087010c06b80d4813f04ac092812d0c6222f201cc09f007105ae58b816b163905c60b88b1c836f0d5400140f781ee2c5a0dac0910b8106ce53d8b1c8183030405641b1896628d20d5c28f055e2ce4589849304fd02ae6a080aa8087010c1d941a9855a06720d3c63112aa0be2021c3fd00862532033c0671639016602c8b1c808b011458e404980860122040c081163902ce0598b1c80bf017c58e416d82da2c7206bc04301ad06960fb8b1c811f023c58e419986262c720cbcaf1163906560218bca8327010c60741918fae2c720c7c9a51639061e1408b1c82ff274458e417d97ca2c7206cc0d9163905ee4488b1c82f328fc58e417795522c720baca05163905be46b8b1c8117010c04541658a9e2c7205cc0b91639058623e8b1c81cb039458e415f83322c720adc8b11639054645f8b1c829f010c44f414980861b4209cc04317f5049e31a8b1c823f010c5824115808606a201ac0351639043626f8b1c821311bc58e40ff8a2a2c7206fc52b1639033e4668b1c819726e458e40c991a22c7205fc6d9163902ee4d78b1c814f2a5c58e40a595c22c7204ccae51639025e5e88b1c812326ec58e40878dae2c7203cc9970a3e0512033cb1313a6019a039cb170202004a025c127025a012a021c0431635011e12882dc8087000c0398047161e010c5888b130f321b3c0598b170a26265c1528ab5096e29e405f82ec80e7011c5878b13051e155459d40478006011c0508b3a80b328fc5844047810e010c5888b130d9e016c3cb870a804f05bc013404581420c4458b86310a99010e0018043055e0c345fa8b0f00f2000c18682af085e01ec58b804510662b1c039892905be1d7c36d850f1626))) (q (q (ReplayFast.packedGroup 6 0xcc43fa816301b204fc0b38169121602144998b49071a04b45cc8a7c800f001c01680b30f2e25fc03e80370d621c1454183530fce142c4b0400780ba2c4c00680571d8a2c5c61580ad00923b3c57b8403008e178c76e8add127224cc49782a70efa00ac7978007005d000672d803f128a2bdc20180431e7e1fd40b18071008a36a43cb806b00660002022c05f00c2003402b8d411aaa31bc7628b171d62026c0a98bd701a603f4135803d17a9010e02e800d00ae396c4a2862f190a3b1458b806f1db63b7456e8939007a3cbc151802e807b2c4c51b85c910921b8a019c50b006500e60048024806b18dc589402980be00d2010c0050062084403d852f0071000e589800302022c5a001c009004a017400280571626003402f8b170d5602f47628f2f00d2350436a863705d6028c5e287f502c6374c0a58c3d029201fc64280450f66000c03c80f7027e242c042892300423cfc01e87b90086038c4758bdd02362bdc31788cf00a2192406d4003800a015c02e80150062002402f800d16263cbc58b86ab1a821b540a582eb0146374c03f8069178a30f40a48c85008a1ecc5248ec5012e396c31788cf02a2251458785610142000c57b80d300520044297802d0c9235540288ca300da0fbc1de403d801a1fd4524859709661332010c331007a05a453e8393071a0082038c3ef19460ef2035cb130f2e02cc00086190302083a034cb130f2e04940004061819a00c202fcd9300130034004405d801a39ba02cc0ff056e06a4090811a801b03d4006404b825e0012022cec50209009e79f802e801b001400a8b0f0642028430440019626031c006870b0002032c04883ea801b00c4002801500b2000418680cb004e024458d804b001a011405a8271162e240c0794045800202445898405008a12e458b851101e5009e00282ad011100960028061006100060028015061a2c4c0598001023603fc0b080150062001458980590166000408d80ff061a01ec58b80c9019e20e417b80ef021d000658b8b13018e02cc0008005006203545898099014a2c6c059805f161e02843fa852f00ba186431b8a490aea1efc0138a0880031c2c0498acd0002009202ec01500621fd400880b319461d9c1de80d90e1e017202fc0d5018500e600a800501420044186825f0072182202cc059017a2c5a02cc6a500b101765258bc880b32c4c58b878311c60164065809110720fac06f4059800a2c4c0598b0f0142046c05840579dde005600a8b1280ab045c0054053800a0c5c03d8b1b08720f4c02a8288809718c40d381ab05fd0116065813080632c6c58880311626031c3cb8637159900c60188b0f16262c5c6658045021604440258005002a028458b87670c7a0264052830d1622031c059831104ae005c0af87970c26292448687bf06a605743f3809f0d3e1c142c78a1a8097012c02f807500b1012e58980450c7a2c4402585eb0171012e0028031161e2c4c00a80a1162e056c0048d931ba6332c5f180a300fe18bc7628e6f188230f472d8b5f1b4e236402984391e5e01143b3863d0216041c03d830d1dde2c443fa8617012202e4025812300ae2c5c072813d11d604fa02bceb1130e015c79f833102be23dc09f82c305ca05043d38dd3171e0bf4119815880af261c58980151dde2c5c3178ec51cde396c5d380af0f66374c02b8b8f144a1dc41518a7301ad015e7378e5b174e18bc762894500de00bc56e88b880a701140848b10808b00140188b0f162602840ad8044806700140198b168097001458b8b110166142c38a81af0067040c38380ff0ebd005e00287df006500460028011002e297a022cb171622031c05987970d9a186403b8af3008a12e4076826301ce05640ef87e304de21b411287e4808b292403b879700962302019c005002a003456a403196262c443cc810d0c7a18fc5888799018e02cc58b899716f6144c2dc808e805f3b1402280fb00ad00b636a8d931ba6019c324400b81820edc3a883f50eca002c021401582aa2c5a009c119067a299a002cb13000a03d45878309005a004c04e8bf48027004c0548b1702c62c6c049811d005e031400a85490062049c0688bdb00d6029c08a80330efa18dc4ee8571025100be07a8b0f005a00141848bf4805b0ab404a8b1b01ea2c3c0298069005a0274017834900b900be04a8b1b07da05a4002402d962e1fd40b18a49002602a407f811b00a601a401685c90c6e1df40388a09014e02ec08e802f0ae219a433589890e6e242c216402f80a601a401680130c6e1df42528a2e805b0ab415880951636001441f802f0059014e1588095000a03d45878053028e1142029cb1b05620ab4651809507de292458b87f5002602a40b180ff023603d458785c90efa18dc0388a090c3219bc5888a2f094e2e141688b0b00a604ca038cb1702c6004c52480710fea029c05d89cf13aa07b45fb8660812b004c0548b1702c61fd454e8b1301c2025c05f89d7012902fe00280bf01ea2c3c1848bf4817f2c5c3fa80131626038405f8a490152058c06280d101ba04ea070cb170fea004c0b18005061203d458780a90272053408d80ff17e9013e07c80e1030a013a017c0f5161e2c6c017800482cb2c4c3be863701bd01ce2b080728117022c3d9414d802602a458b816313ae2a72017c14d005d017e000805e806b00045e280a317c6) (ReplayFast.packedGroup 5 0x18bc60e8026805300c4001804b033a10e458d83d304ae0234009402580ba2c4c004806100be015c00680211d62005c6e98011001600540a48d55070a2f1461e802d1856013c6d4876901061c4405b8af70806019c762815301a500860548b130006068458b8b1b0002047c4ef89e5001618dc37a400b8062000c0cd8b1b0041000e018800500120174006806100be2c4c02b852f0006005c6d48769002235541c28bc51ba630f40418ec5162e3ac40258439004a213c12f8015005a019c0a48c2b009e1c4457b80b70806004c135815301a608dc01e800a80270014589800d0062292458b81630fea09c431b8b1b0002001c186803b0cbe0f4c12b828900a6233c44b814501ce085404389c30ad22e2462d400380ba0024006806100ae017c5898eb1002e374c0088025002a05246aa8385178a30f40168c2b009e32146d48769010618bc0398af70806019c58d82751d8a004c58b8b1b0002053c00140138026008e0a980d28023017c00480171ba600440a48025002b35040a5401180be0184006800500ba015c01880f5161e089c29780171b521da458d8dd3005230f40418eb10e2202dc6428ec5000e18bc00a8f2f0376012c07480110f66328c01187df009a396c01f86c701d6251457b8ecf183a00bc0698f3f0bc604d41f7813705c60b9c398818b030500565248b1316362c5c0a780a902c61fd4019801501fe046c05380bb00562c5c01a8995131215c201ac00d0cee1332015c0010c6e050c0158263093a019200ac015000a001c47b4033800a03d45878063006600c4589800501522c5c0b1805880670054002800711ed00ae58981630125005e5898637018e2c6c00087971599003e02f80570c5e396c2068113187a022c0074011802200c2007c05d001a015c61580ad009e2bdc02d800e800f2c4c31b800516260284587879f000d004658d804b0169001e00280a1161e2c5c14780df000a2c4c050828f132e15cc0784003962618dc0a28b0880032c4c000879f006a0432000c015000a017c0188b13161e332c050852f00222c5c6e980391a82052c00080ab029202d4038879702ca1fd4138854102ad000602f8005002a00c402e8057162600340018b0f0a5e02840088dd319962f8c05180391a82052c2068c3d16be01fc7628b17061a3ac404b8711190a02dc000805d001a017c00a800500122c4c0188003161e02846e98ccb17c6028c01c8d41029601fc758840d187a1c4405b8c8503762c5c01a830d0132029403c83050622095c00b815f064a292450d8d55000e005400280311626000c186825714362c3c0508311064a2c5c0af8017060a01e40dd80351e7e)) (q (ReplayFast.packedGroup 3 0x14003807b061a000c00f8019003600740048041035a004c095400980c20174004805f001a2c4c02b80211d62005c6e98011001600540a48d55070a2f1461e802d1856013c6d4876901061c4405b8af708061b5403383291d8a2c5c135803d00aa003a010c05d001200c4589800d00c2015c02f801f00363ac400b8dd30022002c00a81491aaa0e145e28c3d005a30ac0278da90ed2020c38880b715ee100c03380031d8a012c0ce80130045007e00680611626002402e805f0062015c00b80111aaa0e145e28dd3187a002c00a8149190a00b46158b1b000636a43b4808300423cbc025819d004a004c014801f0662) (ReplayFast.packedGroup 1 0xb17163600043478b1280032c4c00180010c6e05140404003800603d458740038062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800000a0000000a0002000000004000020086004000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800000a0000000a0002000000004000020086004000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000a0000000a0002000000004000020086004000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 74, 85, 86, 91, 101, 122, 157, 173, 175, 205, 207, 231, 234] 0x4800000a0000000a0002000000004000020086004000420000000000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
