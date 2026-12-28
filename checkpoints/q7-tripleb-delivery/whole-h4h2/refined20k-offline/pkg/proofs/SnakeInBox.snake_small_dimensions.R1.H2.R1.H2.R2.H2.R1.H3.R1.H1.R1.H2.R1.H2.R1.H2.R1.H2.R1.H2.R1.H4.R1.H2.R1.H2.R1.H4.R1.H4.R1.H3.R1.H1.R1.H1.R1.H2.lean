import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc8589310)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe3dc024e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x114e2226a)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e2444788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x124898)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xee19c2b847)) (.fork (leaf 0x1722a452889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10a60d264)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf0dda256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xb8569236)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x12363f272)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d632c5586b)) (.fork (leaf 0x19623445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x122894)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x103e003fe)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe95cb252)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc758e3)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a228448889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12681c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1348b8)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x5b036)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf8dea25a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc157b2f4)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x13c848)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15224444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x15629c51883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea19422825) (leaf 0x101dfc260)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe65c5388)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bd))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11762744c)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4780f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdbdb024a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xd219c32863)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ce12422)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xbd5732e4)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x126e46274)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a2344580d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x123896)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc53827) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x107607262)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762744d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xed5d3254)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xb4561234)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11f637270)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2644a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b45282d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c268)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfbdf03de)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc4d82302)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13d8ca)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xca58d240)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e891) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x128820)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13683c)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd95ab248)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22e454889) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x133836)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4d897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12c828)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xba56d236)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x125643274)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xde19c17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x105e04262)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeb5cf252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1388c0)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1a625c49883) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdfdb824c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec5588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfadee25c)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xc357f23c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x12ce52278)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xce595242)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe3fa)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe7dc8250)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13783e)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdcdb224a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10de14426)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x7)) (.fork (leaf 0x17e27c4d897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12d8aa)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbf57723a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x128e4a276)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd5da4246)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b264)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17627c4d81b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xeedd63aa)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xb6565234)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x12163b272)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1da2b45282d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x113e2026a)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844f89d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12f82e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xc6d8623e)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x104a07) (leaf 0x130e5a27a)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63b4758ab)) (.fork (leaf 0x14622c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x120890)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x19222424809)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xea19431825) (leaf 0xff5f73ec)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2644b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe45c124e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x11562326a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb215c2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10ae0e264)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf1ddc256)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xb956b236)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13a8c4)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15626c45883) (leaf 0x140850))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd159b244)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1318b2)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xea5cd252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xb155b2b4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x11c63126e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4688b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdf5b724c)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x110619268)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x6d05a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12e82c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x11e88c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x12be50278)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xcd593242)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4b817) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe75c7250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1de2fc588af) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x11862926c)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de39c678af)) (.fork (leaf 0x16224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdc5b124a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x10d613424)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x159eac556))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf5de4258)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x11d80a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x13b8c6)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd4da2246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x132834)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4d893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xee5d5254)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb5563234)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x139842)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2744a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12781e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1da2b45288d) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1358ba)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfcdf225c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x11f88e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x12fe5827a)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18628c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xcb58f240)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13a2540e815)) (.fork (leaf 0x14e29451883) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x130830)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x1458da))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe5dc4250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1622bc558a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x116e2626c)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x142854))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12589a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10c611266)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2844f897) (leaf 0x149862))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf3de0258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xbc5712e0)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x125e44274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15a2744688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x106605262)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4e89b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12a8a4)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63d479873)) (.fork (leaf 0x1a62cc49883) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe05b924c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622b45582d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x610a212422843084)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfb5ef3dc)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc3d802fe)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x12de54278)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13623445883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xcf597242)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf616c1d81b)) (.fork (leaf 0x16a2b452825) (leaf 0x14d86a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x129822)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3ac738e3)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11a62d26e)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a224446889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10e615428)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x5602c)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf7de825a)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0xc05792f0)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x129e4c276)) (leaf 0x1ee39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd65a5348)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c264)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12b8a6)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11b806)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12263d272)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2744c895) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1da2b44682d) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11462126a)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x18620c21803)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xc758730c)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e84c)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3ac7186b)) (.fork (leaf 0x12622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120810)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd219431845) (leaf 0xff5f725e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2744a815) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe3dc037e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x114e22442)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e27c4888f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd7da8248)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x10a60d418)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf15db256)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xb8d6a236)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13a844)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd0d9a244)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x131832)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722844c889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe9dcc252)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xb0d5a2b2)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x11be3026e)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a22c448889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdedb624c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x154878))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x6a054)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf95eb25a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x11e80c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13c8c8)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x121892)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xee15c1b817)) (.fork (leaf 0x16629c51883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd260)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe6dc6250)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1a233c668cb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x117e2826c)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdbdb035e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613266)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf55e3258)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xbdd742e6)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13b846)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10760740c)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762744d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xeddd4254)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xb4d62234)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x11fe38270)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1aa2644a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe0dba372)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1da2c45682d) (leaf 0x185703604))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e899) (leaf 0x14b866))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfc5f13e0)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x11f80e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x12f65727a)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18624c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10114b) (leaf 0xcad8e240)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x14227448821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1005f93f0)) (leaf 0x1be33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1288a0)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1368bc)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e27c4788b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd9dac248)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1338b6)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4b88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12c8a8)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0xbbd702de)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x125643484)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd259d338)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x105e04406)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12a824)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xb2d5e2ba)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x11de34270)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1a626c49883) (leaf 0x145683286))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdfdb836e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b4558a5) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x110e1a432)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfb5ef25c)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xc357f2fc)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x12d653278)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x11e23445883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xced96242)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff260)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722644b889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe7dc838e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1378be)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de33c5786f)) (.fork (leaf 0x16224446889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62b45588b) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615266)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x87)) (.fork (leaf 0x1be27c4d897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf75e725a)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xbfd782ee)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x12964b276)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141852))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd5da4346)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b414)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422744d895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12b826)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb6d66234)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x121e3c272)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2744c895) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe2dbe37a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1da2f45682d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x113e2043e)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4e821) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12f8ae)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758723e)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x13165b27a)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc9d8c240)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e634c59873)) (.fork (leaf 0x16e27c4c897) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe45c1380)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x115623444)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd8daa248)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10ae0e41a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf25dd256)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb9d6c236)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x124e42274)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1962ac45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd1d9c244)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x105603262)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xeadce252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x138840)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a625449883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdf5b736c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x110619430)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12e8ac)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xc2d7e23c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x12c651278)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d638c6586b)) (.fork (leaf 0x19226444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xcdd94242)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe75c738c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac678cb)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x118e2a26c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224447889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdc5b1360)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023e440879)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x10de14266)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x85)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12d82a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d88a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x128649276)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd55a3246)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf61cc1d833)) (.fork (leaf 0x15229c52889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x108e0a264)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee5d53a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb5d64234)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1398c2)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1aa2744a893) (leaf 0x144858))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe25bd24e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de39c578a7)) (.fork (leaf 0x15a2944682d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11361f26a)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11620c05803)) (.fork (leaf 0x1822844f89d) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfcdf23e2)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc658523e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x102a03) (leaf 0x13065927a)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcbd9031e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xbe15c0f817)) (.fork (leaf 0x15629451883) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1308b0)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe65c5250)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de39c678c7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11762726c)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdb5af24a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x20238440861)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10ce12266)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1be2844f897) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf45e1258)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xbcd722e2)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x126645274)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x123816)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x106e06262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xecdd2254)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x11a804)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x11ee36270)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe05b9370)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1be35c4f897)) (.fork (leaf 0x15a2ac5282d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2402803004003004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfbdf025c)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc4581300)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x13d84a)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15623445883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x122814)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1298a2)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738e3)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11ae2e26e)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4768d1)) (.fork (leaf 0x16228448889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdd5b3364)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762bc5588b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x134838)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5702e)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf85e925a)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xc0d7a2f2)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x12a64d276)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19a2744680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615429813) (leaf 0x124818)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbe15c27847)) (.fork (leaf 0x1622a452889) (leaf 0x150870))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c416)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf05d9256)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb7d68236)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x122e3e272)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe35bf37c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x114621440)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x12222408809)) (.fork (leaf 0x1c22844f891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfedf625e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc7d8830e)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x132e5e27c)) (leaf 0x1f63bc768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 37 3 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb92173c63111c1035647486a501aa0b820b3c1671ad10b960b38d6684df152c295826e85c722b445288f485c31f9c47442df89d6258c27642db91d20b643f087f7115a23d216cc8e90fc6267c3f342d3816e02cc2bf42938f82113c14942a985522382163c4a908dd0b0641489a1104d0ad62da85b911e90ac637f89930df9059e6b181671ac90abe29787e0855b19dc15442ab8fc2039c3f442a9916a14bc31342818ea60a02149c4e512e2139a147c551105d0a063a88130822b045446f427f813202cc0a1427d8b4a25ec2d3427b8e461c9447a4279897e25c425e42778d5623a213ac317127a0c62139c71513261c4a138c8390aa22144362882683e307c40f5812c84df05342f485190a2909b62f4889d111509ae296813084d3237c29585a484cf053428c85550a29099614b82930269043e08788de84c718fc12a425d8e2e263c38d42598f9a1f3c09842558e4e1c840a142518f0e1e2c0a1424f8a561f3c28a424d8e8e1d2c0984247849a092c09640eb8eca03ac3b442419b0a36520d7c1af178108fe0d78bbe847706bc5de4239835e2eea115c1af177105d60ba8ad4845305d4569422782ea2b4210fc175159d086e0ba8acc82f705ec563421982f62b12105c17b158508260bd8ac0840705ec55f417f82fe2aa20fac17f154d07a60bf8aa483cf05fc55141e582fe2a820f1c00b153107860d38a4883bf069c52341db834e29120ebc1a71485074e02e8a26833f067c50b41cd833e28520d1c1a3141106a60d18a0682fb27e40d4817d13d5072e0d489e683930b1c47241c7913a120430841c391d222cc0ddc6a90fc106e6123812c836f14942d641b38b66146c2c341b197a61aac5ea41af976a00045db41ad9556147455641a58fa21f4c098419d908e1faa0cdca1f0906288202cc49500b223820bfca9d029a2a7a0bdcabb157a02a6054853311d102a646f80a911c214d447441799556249455640cd95ae2b6406680d911ba154c46f417595920564565408195162a2448f8a6080bf020453a400b80162a1453a816f0016061c0d38a8500be28e45248a590016069c02e8a8500be2a1c5368a6f14c2295452381ad146d05be48d8a4c80bf29d451789111461002e0d7805f034e292c0c38a3d034a28b40cf8a1d02f205d40bd817f033605bc0058d931b2226b2005c00b137505be0b789c88337066c4e9417f82fe27820bdc17b13e105d60ba8a0082f30674507405f834e061c02e819f0346297452f8a4d149228e451d8a311452285c50481b102fa05e44f489eb13ca276402f89d6836327e426b89f4835f069c0c3805d14e229cc53081ab14b2292451d81ad944e287c4868a208357298448b8a4c835306a44ea814913ad06a60bc89d8834f28fc0a78a40830f01740d28a2a80bb069c0d4818702fa05e44fd89fd13ea27a44f589e513b201744eb41a98346282a0d3c19f143106960d281a3033a28320d2c19f1435068e50180031409067e508814b142506760ba818713fd05d60bd817513dd05ee0bf817b13bd05fe0cd817f13a1066e0cd819d1b22363c4d5419d801626e20cdc16f138d061e0ba817d13d905d60bd817513b905ee0bf817b139d05fe0bf81871b1e36344d44187801626da0bfc16f138905f60ba817913b505d60bd8175139905ee0bd817d1b1a362c4d3417d801626d20bdc16f138505e60ba89cb02f205ec6c48d87134505ee00589b082f305bc4df417582ea05e46c58d89134905e600589b282eb27040b7c8d91379002e46a89ae801300244ad800a82d300244ac800a82cf00244ab800a82c300244aa800a82b700244a7800a800f002449d800a800b0014482800682b300144818006829f001448080068007001447f80068003000447e8002829b000447d80028297000447c80028293000447b80028287236c46b88f0826b236446a88ee8263235c46d88ec825b235446c88ea8257230c005412990ca002a092c8630015048e430800a822f217c005410d8f86002a085c6bf000d041e35e800681ff1aec00340ed8d72001a075c6b7000d03a635a800681cf1acc00340e58d62001a071c6af000d0386356800681bf1a2c00140db8d0e000a06ac6850005034634080028177152400340b98a8e001a05bc545000d02d62a180068167150400340b18a7e001a057c53d000d02b629d8006815714e400340a78a6e001a052c5130005028e2878002813f1434001409b894a001a04cc4a3000d02462508006811b1274003408b8936001a044c499000d021e24b8006810b118c003408388c2001a03cc45d000d01d622d800680df1164003406b88ae001a034c455000d019e213800280cb108c00140638842000a030c41f0005017e20e800280bb106c001405b800e10640024053800e105c002404f800e1054002404d800e1044002404b800e103c00240498006103400040478006102c00040458006102400040438006101c000404180061014000403f8006100c000403d87f6002201dc3db001100e616f8008806b078c002403383520002018c1a3001100be0588004805b0234000402b81120002012c0830001008e031800480430124000401f808e000200ec0430009006e0028021000d0066002801d000d005e002801b000d00560028019000d004e0028017000d004600080150005003e000801300050036000800f0005) (ReplayFast.packedGroup 6 0xf3c65d423b82b6332211cc239079e32da11cc15b1989089e113823903622f7a11cc3d517d9089e1e98bfa843f087c11381b117b9089e1ea8bea843f0f4c5fc420b8416087c0d88bda843f0f545f4420b87a62fda104c209041606c45ec420b87aa2f9a104c3d317e906be0d7820907ee2e92104c0071765079e11f81e707ee2e8a0f3c0071761075e11d81d707ee2e820ebc007175d073611c81cd07ee2e7a0e6c0071759072e0e5822700e22acc10541cb819a2b7a0d4c1a9043e08240f38ab08353033456e419b83ae0f0c0cd81cd0352072c1ec43838c6a18e431d8637072a1a7c0a184450e2e0e241cb40d383560cbc098844b0705023e0a680d30142023a1efcc7718f20ce41ef438b91d21a7c1c5446f829611cc237439f91be16cc1cf416982d2231c46841fd800207f21c0c14b070111e60a584a9070111b60a4838288d7052c163419d91d207740ce41b383662372127c14d049d11a654584fb1511119e2608969098d1196307896b0c19002633e800910b21efc469427584ea239a137c7cf04dd118e2d488de88c318bc470445f8c56238222ec62d11c1116e31488e088b316ac46f44578b5a237a22ac58911b9114e000868c82c3058443344518fc623a2219c7eb11d110a63f288e8884f1f8447444258fd223a21fec16907f90ade15b88e48847053c25341b5800206d2210c00308c90c4e18988e6883f0534047431b8636239a18bc31711cd0c5618a88e681f303e446e40f381e62372077c0ef11b903d607a88dc81ef03dc46e440f829a14520b1c16311c110062c388dc83d3160446e41db82d223420d1c14b08dd05be004840080e307a40388a93151213ec5454071881e076c53a816f03b629d420780710346299c52781d70786066c0e681a907b2072c4f1890713c905be5308a6502de068a038c07114991076240889d0a3a181a078c0f111b9106e32f84810985106658685bb161d105e177812c87cb00241f28400836f237c2d981b6882b2124209c82b132a208a1ecc3d913ed076e0ed8a7c863f0c7c6ac4411863e355a207c1db14fd066e0cd8a2287870f0c519440d8242172446f440b88fe101a204c5a711bd101e31c860a822f210441681170e31101669a884b1a6d08b6612822d184d100e5af863d16c10ffe63b878d18f10fee2e3813702860fe6002813487ef2e6c0cc8b9887cf2db45b78b5f16c22d4c49c8b4a87c730943948c2687bf1e7447a43db8c4e23821cec8e5122a0ada166c255073a050a089c11311bd0ab644d889911e9078e428832f1045077e47282b9059a0ada0e9c39101820d8a0d5c5550ab604c20ccc1990cf623820d3c147028a04b20c3c8df0a5e0c8a0bfc06f01061bf20bdc149085105e62b1855d026105d647085270c6e18aa02fc2ad11c1017614a829111e5002e0bc83db02ea05ec0cf8ab902fe077c0e9800b00ba061c0d38a9915122a6c0d5805f149a2a2c25d8a2080bf289c51d805f149a2a2c2648a3080bf292451b8a4714b629b402f8a8083a7074c52a81e3010229a20efc1e30102077c5368a8300162a6a1edc0cd15c505e657b8af507b62b940bc8ae687b7067c55a8219045207d60668ae0833f07d41ed81db1506067c0ef8a6e87b72a5c0ed8a7d14ea2a5454589211511076e0cf8a6b14d206ac0d1c17d14a1067e0be81d314ad05f60ed83db07be067c0d183d902f90f7e0cd8a2487b70f0c51a43d993e611444fa4007974e001c5d443d597c200145f143d397de1b245f843cf99621f0465943cb9a5620ec69643c99aea05a46bb41e19afa00246bf41df83a6296c0f083c3030e28e20e9c1df0792066c0e943c9878628da0d8c1b111d1057e0af88e0878728bc02c8a30877b2a24545850b0a0a050a1dccc1f186630d46128c271832250c60843a782860e860a7813483fb07540fe81b4873f14942d5439d8d2a1c1a1ccc6390c6e09521c9c00103e60e4a1cbc73511e90e56389871d088a0e240a1872d11e90e263958388872706f40da438b8ff61faa1a5cd090696342a1c4c73102850e1e23f87a506890e0e255842d08510e063a7847708dd0dd626684c286e312a4255813086d709a4098436188fa052c3a78485058d0d5e44e860886ab03940708344869302b40538608816302140a180b1016e18221a3c8df0b5202ac0428142868b1d8c4cc876a86870d0c320827a8157237c19180ab0b510d0e322864904a90d06118822f02690cfe46f86770a520c8a19ec05102690cee5af864d16c10ce663b8c790f450cde4448999112106e612181b882cb05944704035850600d414443358b062372199c8df014e02c42d3433189d20224162c4f50285072616281c909890cbe36786d102610cb618082ff02590cae1b4837111e50226274808909c90ca61db82eb07590c9e1288285064b1e7c3d281428647169446f402f805e04d2190cd5b07ae357218fcd531aaa227a088c92702210c763f787f511e90c663e587c902610c465898b28861f13dc27c82e2861b133c26d84c48617121c316430992ca13ba139c6a910aa09ca183c8e10cee12342f982a88557096415543058132024425e42d385a62372181c52b0fc10bf669f81611a810bee63b829918f10be66848d0b0ff61ff40a142db8a4a13dc27c82da85ef154441442f59892317a174c55110a21b14160415b997e056c66042e59abe)) (q (ReplayFast.packedGroup 6 0x109a1d7c3bf075e0eb2316c2d1073916ce62285af98ba31bc2d7445591c222d42ba41b391ba16cc28d81b312c21152315c0bb08c116d62da84628c53340c29c85ab0c4f345c6798cfc8c4b07e40f985ec8c471a44229461f891a05e2097cb0d025e2c3a30dc41915f60fda1ddc3bb07f90c2e62b8c6b190106a630489730c1505f6470825507320c2a040c17d010206a230ccc051831071e28d8667038d184640f88191115183e5868121161d180e63b82a718f1165639385948b9b06942e6460191be149421280b908ad100605b84008bff339c67e4091812211fc1ab45fd83ea08a2034c8df030e14bc03445fb961a171c58745f78d560a3221cc727087117d63e885ee864b31dc1928c78810f023404387688123026c04887688bdf1a4c2294201840207ec09645ed827204ec09645e58e2e263438c45e3888a1c5a174c83905d1176658685c1161d175e5e186971789175644789a1111901a603484568ba71f04222825c8b5f144c29e85151932148c11d85ae8ba3016414145cb8c6a172a2e7c7c1089e1c5a2bac8e10c6e15d22e6c1310a2e103a2e5c63b11e917266378c8483b307640da45bb84aa050c34e871c8b7320cc41b88f48b5f14cc66c85ab19d6340468a45ad8d52211c38e45ab8a76129c0b384b703ea0b9411445a98c72050a2d3c6390845169610081fb034d168e59e8b528b2b16544c685a0887310e42cc45a1888e214438c45999072165e380898b0e05165622388510e2d09ce22782728b2718e422e45918a36181a272c7bb0926113c272458f88ea068a2c6c63708c1162e05d80af08c1162621b84f50989161e1b781d286fb0df41b145858f5610ec2c0458389ea09fa2c0c4810cce12fa2bfc0a9084d15ee39b873311e915e6279847b0985156e2ad88e08aef238445a855b073209542bac52708c115ce4208571906220b207cc8dd01e6248c07c437588ee0dd4235456f885e05ea063c0c702590d1e389871701c60d1a0eec1b503fa0774389456d81160264275456b88fa13cc26145698286095434f871c8acf23842ad88e88abf11fc305809b0ed1156e243863905cf0b9c4bc845c8ab30f341eb88888aaf04e4047416591c2058c48981648223237c088810e882f0bb420b455591d222d44704553812a03da2a6c1bf0369152e08c811d04c91526050841e81df03bc49680f08a8f046408e81348a8b0bcc2a1c3b70759150646e8027023a03d229fc205040e04b206fc0df01b6109a29ecc85190e0bec6358c4d18ad13366718cfe8947338c67c423999a6329c11c44a198fa324224fcc5318cd12766158c408937001c60a4499980230521e9cc01183508ae11583d2892f2d945bc449596ca2dfa248c231169d122e59c8b4e89072ce45aa421b84362ca2066c0cd160911ce5758b0487f7033457f43f795d62bfa1ecc3d51a1e128c67b43d5879e128c67d43cf879e0f542508cd4879f0f3c67243d587aa08e424f8ca887ab0f2c24e8c9287970f2c24d8c7e8797082424c8c688413082424b8c548413073424a8c42839b06c41fb8c2c8363001c1ea8c16800f06c40e68209000e2f2a0d8c1b1180507361e481cd09222e421e4c3c309162dea1e1c3a709062d9a1d3c23108e62d42118c23107b22cea118c21b07962caa10dc20304362c52101c0cd04062c02066c1e5019a2bb2117c2310e5e1ce411783a6863f170409983fa858f1d4c23a814b0bd6123c163417d82fa13320d4c17d14f206a41e48a9083cb05f40f283c314f50bf617e831e896b12d418f44bb85fa12ea29dc4b5097514e66838d1a8a6f341468d45359a0e3462299cd051a3114c666d8cf08a47336c6774515993a08fa289cc75191514466398c8a8a1f31d4644450d98e63222285cc4918c114166108c3689ff308c61b44fd984630e2278c227181906be5c281ae89cf2e1c0d744e396ba2dc226ecb5b16e1136e5ae8b7289af2ccc5a3400b80162c82269c00b163d133653c81e482fb13340be8a52899b293c53341e19ada0782114cd6b03c108666b68d7083eb35ac6b8407180e22c220e5c071160d002e038800b1615067e0e58aee80e313340fa8229043201c40cf8ab6899b072c57944c983962bc20f0cd6f03c1059e6b08166863f354418f44bb9a9e0c7a208cd4d082112de6a5841085fb34a417e44b59a4e0bf21cbcd25072d129e6918396872b34841ca44a59a3e0e52251cce1079f1284668423f995e08fa11dccad0475056e655815b079e32e20adc15b198d128624f84a1194a0f3c65a44a182b6330a24fcc8f093b31ec24dcc650933314424bcc3f092b30a41fbcc1307ab06c45ff422797a2089a10fcbcf043d082e5e6820a87a72f2410441b1800e0f4c1ea8bc703622f5a1eac3d517c90f4e1e98bf2835f2e5c0d741e7972a079a0ebcb9303ad08ae5c781cc800f12441158007171a0fdc5ce4007800e2eaa248cb7709172d8c241cb4d08e72cdc1eccb2707972c4410dcafd0407033457441e5951e06a2066c3c9019a086c1018aaf151a0792066c0cd15b50f2653b83c3949e298a0cdc9e5033509064f1819a83c309040f083c91af507860f08d82848309041e183c91af10f0e0f08d8085fb0bf469e83cb1a650bf617e8d46872f0e5c69d83cb1a610e5e17e8d44872b0e5469c83cb1a5d0e5617e8d42847f08fc1e78cbc847f056c665423b8476) (q (ReplayFast.packedGroup 6 0xb443ca47e195ce11cc46e8b171632183c57c83f688c7237c0cc844f08c51e5647281ed0f291f7e059814286d30da41be47d591c222d42ef85750b5211823e9c8df02f20c8a3e8c8df089e1d1222ec199032a11721ffcc8119060ffc631849e851f214414747c591d214bc424842684930924472446d808611b23e1c2c509d11136197844c85870b0c4794795857a0ada3a2c8df0cee061a271c47d09e61312236c1ab08d9136e27184db16be2d845ab8b4b12722d22387c00d002206e40ea82d1050514c653a86b70101148e6128745184d145628a8530847f08fc298420b847e148a0ebc1d70415072e0e58b1a8de301c458e45318de214c2113c6f119d9087e10f85d7044e303a361c21f18151ab610f8c088477326c11d464d80f61e522e1c3250b8a170c1ef460180921f44356456190921f1c32644ad895a15820ddc60111d100ae0dd88e8804b00ac01245538aa62372355c6ab11c117be36185ee8beb1b2c2fa45cf85a2173a367c6cd0d9d099e024826686831cbc1a0873902b119961a8870e846b0bb411a81bf03f9197607480ff0cca1972239c4c908e5116e22d88e08f7322cc4494631907218c23d8c4370e091ea628c86068f4701f42f6479b993208ea136c7d304d91a163a4889d0bbe1a123cbc8e507da01f43c4479580fa04b2347c7c70d1d1b3e22486ce8f2711242b746e188921b823c8c3bf02851e3e13381308f1b0bc4179812c8f13150c2a282f10259099e02280410bb6099a3c3c5150a451e16101821b0622183c57c46fd9902056e37e8c9502b51df6261895d09891dee17c88e88eef30944a18c268943128411c477391e60e1408f810e8edb337c673476b889e1c5a1f7c3ef11c91da6362883b105906ee42381ba81930314064812c8ea721243a8c17910451d0e4708b4908061cfe5a98b6883d3237421d81e88e7701ec29f43e796de0f9c5a48b528a9f08dc1e68328889b11342a7842d02f514765af864716c1025e04b851d11b91c3e1a788e9026a1fec38747318de233aa2bfc57f083d1cae144893f050d00be07b801d005d17de35385f68e5323a4219897708511c8e2f3889d11291c7e00182a302691c6e44e86068e1f000c0a145558d4e114a0e1c85503850096012808f0aa9178646e80f5012f025c47345b587c630ba09fc5e1027e23821b2c8df0cde16d209bc36506f904ce5868b0f026604dc09a42c589e60b12274c4e912da13b2385c4af098505660ac81428ce3227433846ad8d2e1ab422947018cca1d9a314c2410c5116ce1208699080a30d46238c2f0b6516be1208699080a16ba2d5c2410b5512d612084b487ab1a64202819b0bae06b41ea45158d32145211cc4050d3208e2252c24109490f3e0d684050d32066c2eb83cf19fd056e34c815a899306b4264422b8bae08aa003c1ad0bae066c0038c1a8417175c10543c3835a066c1e18b7e843f175c10f44f18bae13c20e5c1ad0395067e0d6819e819b066c0d680cc80e306b403842098336175c0d6820918cd06c60d685d7033606c224dc19b035a175c24d4491835a066c24843a7835a066c1d341cd833606b42eb81cd18810fee0cd81ad07f50f260d6819b07911bfe0cd81ad07862de210dc1ad0336086a101c1ad0336080a0f2c1ad03360792040c1ad03360202118c1ad033608c45aa44d78016135a29dc2410a750bf612082fc8977090425d439784820e5a253c241094d14c620285308a471014291423b8d3208ea11fc699193e08fa37ec40519ad1bc62028cd883b71ec40ed45618cbe158200ec0f1003a03da377c07b00fa105a372c91d03111b86255856302f51b7e09886bd0d261d92367c4ab0ac615ba360c56503c5196e2f385df11c2065448e8188886310b421888dd06de196a339c3e7166a2cf2323c64b0c8e050a32dc0cb01e1158633985610cb517be35285ee8d7f1d9c4c587688d7b1d343a78130845f30941178c26854b113c42a8712853b0a7415288f28d7707cc0fc812c8d73238445a852f08c113ee54584fb15111ade2578a4c8d6b035c359c195031107a633381e88d63066c0d682030622086c20c8afa8d5f00a41bc80fa8d23059c25b82e50d21116e22d898507b51ab636186c702611aae31c848708bd1a3e1fa83ed066d134e3628828801706b426986ab15f21a74347800a8d57072c005469d8c1e2b92202cccd0faa333a0d6c8e715562ab40d6809711b9090620288e88337066c21f82408d33328c3d98ca08d2335cc0f0468f833e01c2346c41915cd154e08c85528d1720043ff84328d1322d43e388948d0f1a6c22943bf877e1092133c131063214b41334685916e1752341c4f500f21312340c4f5086e1624260c9670981164e47084870b2519fe27b84f911e919ee39e88310e0d19d6279848709dd19c634b84810ec919964b4876c8cbb03fc07487668663050c22283308cab237c428844f02f20d1a329c4f3090e13aa2e9c2d10f8209542e985688c57238447487c7116a211c293862b08491946246846a8c9f0b4442885ce8c9b20e4147464990761c02322c4f70cc6131a2e6c6630cd209ea0b4c83502d1148647487c702621484213880f0b9918fe428844f0e2518c638080e90dfd06ce46e85510365147e09881790a3e1732059c6070166182a2c8c6670b21163647083490b1909f613e88de8c5f02b420443bf81ce) (ReplayFast.packedGroup 6 0x12bc03987ab113a120446f86cf0f8a0d741ac87c71026216c075829f0f8e207440486d50dae1b4c44a8669098a0c3c16287f110790a7e34986bf079a0d7c1ad88751166229445685590f560da41c681fd11e6193414f814d0e56228436f4559889e17342e786b104ee1f742ac87d291571a6444a86df103e0d840dd81429143016423c483d8b7e0582409c8790d321af23e2c5e90bd61b7a3c2c49b06ba0d7c1ad81930f091a66474814d0a561a64326478586fe0e3c46c41d991d20d641a9835d06b61fac0e988df0d9e04c40a6852b0c9a0764213465b8ffe10bc367827911be19ac32d472f8e921a9c2fa46f1836a19320c5c18b0322062235bc8ef09391abe3f987f911e9134647488d302610b0e04b80f68163120409e88e1028a04fc3d5835906a60d741af87eb095e05cc03980770c9a16140da81fd04ee02c436281cf0d620e6416186af09a2025c30488a10b9a19e435b44d18d6203dc0788547087e053c262825509a215d235bc57502f91ac638c89650e391abe45e88ab0b99064e0c5819303111a662138277036915be225856e8bbb177432846738e5e050a332c4a1033618a617d8c4c8baf059c17285fc81630d741ac81b504ee12bc3f588df0cee113c33a88e90fa214bc410881908121c643e282e1020e21a405845b399e633f440944b7896e0b9221ec0930c9903ee35780f701f610f42c0449b89721fa40bb865f06a623941af8073079712042c288d701e1007e0da801f02590c8633986b714c229d427d849a84730c8441e41ad8ce61adc3c2419b8cca1adc33986f10472175c0cd81ad079632422d7c3210c5116ae33283210b65101633986b70d610f6619085ae87ab0c842d543958ce61adc33286f107a9090633286730d6e1bc412081ad080a1a642eb819b07b20e521e7c6650ce61adc37883ce893b199424e40078ce61adc378800687871adc33983c28a17199428542f58cca0bd2066c6b70199082633286b70ce61bc410448ef8d6e19cc24d44918d6e19cc24843a78d6e19cc1d343fb8d6e0fea1e4c6b70ce60f2237fc6b70ce61bfa10dc6b70ce6086a101c6b70405020635b8080862319cc18842318ce61adc118400b8ce6002c5988b4682cf0c840b342e586420b92476c665188923ae3398b2e91c719cc59648db8cca311a46cc8e5057623cc16582b691af1eac21f84be91ab1a7c2b489650e31134626884d50e25234e18c852d084d234612a85e48e5b1eec225871286870e0c34f89650f6e1c6439685ca84c70d0c131827a919f03ac13f480f83160aea2d4c6370b511196049841e8587182c23288a3101d029e47480ad0c0a02d405382c29197197407585cf0f660ada0e6c7bb0c7d02b605680bb05c106c633986650d6e06c424e877703991a4619084bb0d2123163e388e8868f01cc4724089889e02241a344158f8e105224ac49503ad0b7646e809306f203c20b7c2dd02dd1dde3bb8c1086430c844748d5b11823572190c32111c1135e3398b2f09ad0f9e5ac83e691871c84393825508f618f613f85658986257c263417f8c7a05b4470408382fe020c4ca87048187159406188de84ff181c13f860a8a93024c2a448658d2a21aa339cb23027e2c92070c8e116962d5c33940a591d221241df80a501c21b3c35e46878f5621921e8c3d102dd038607088e910920efc05285eb0d9a1a1c367813081cb038407287ab0edd22ee3988d00819f20e417b40c7819e031a45cc49704551ca634f871885170a2c489828c81c7038c083872891532d7c0b58b608e7f05b459a8b61167a1cfa072c0e502161ca244fc09501e9226635b8a7509f6080a0f2c6b703c9223e59f8b531029038607080ed0e5121be3568c1c90d71eac24087628d9b1b2c366813080ab04b402a828290cf23941f4879483cb13ec0f24865885e1c12431c8e5123a0ada36ac6d50dae12fa161c2e11322109215dc2bb05850566151879f02b1218661983b9184a309c39c8c050e5e14742e8c1d716d22df21a0cc250682309a2acc7ff0b1e15642e8428585062514142485390a6222242fc52f0fd91f7e20387de90bb1704204485b8902215a0ebc6f103ad08ae378822a83cf1bc40f344e78de2139a0d7c6f1035d06c637881b089371bc424d41cd8de2073242cc8e9116a1f1242bc89d0ec9214e4c3889282b3056409a416590a6191c31b816490a7050c323863902c9213e4288179105d21363e388471059212e20b836d06c5210646388c90cfd20f6113862919be339a272c4810f510ff603b84af09c90ed61da83fc906f238433b852f090e116a3a8c27703aa0a94474402190a21d4200fc01f00420a0a011c28d00460a0a419c7ab087612fa415c89d0e922232413c5190bc12096024804511be113c3e9481788062db239ccc250e72309a40acb6b166a122a272c67709c9204e6898cdf09450c6e6848d0b0ffa0c6a407c0970625203633581990311200633586068fff17a42f581308feb14b420745078bbe1a2202bc05705aa0a0a280c5010a0e0be2378cb8b0cd62e22038c6f100e21fbc581407180e22c6a3f7cb0d161e2bec4998af88ccb30f41248c3a863734243328d0a862b0c6c18a8923012e237433386068fd7211c47447e98bce227424080970cbe181a3f3c11f023623ca3f2c47703451f8e44e85df03511ea644e86670bd21ea23cac8e50466)))) (q (q (ReplayFast.packedGroup 6 0x48c04f81570c0e18242a9801d0cc604ac09a803911e902b600f88e9004a21fc43888c7119220743e382490902227424d8077095e0d641ae835f06b61fac094819b012e024c32686070c1206d4335866304ee06740c486b1015a048c095819911ea0e24086856c833704a400f88e9004a21fc438881f103a1f1c3a6874f0492120403984af06b20d4c1ae835f0fd61eac2b786bd029a19340da8277033a1ac4290810704aa0b142bc866b057100e60a78388804b007c124889d00fa01cc257803906b20d743f587c7004a04fc19b88b5114a22b447085ed03fa06d413b86c5024a1ac20abc7a901a500963e3801f00720d641af802502520d7c1ac849b003e1f1c3a6874f0492120444e807300720d741ad87eb036a09dc0ab8337116a229445686c50d62066c46f884f0c7e1f0415b87b303b90096326814d0126107c35e802506b2177c47085570d9e237a012c337004a1b3c46f43278cd2198c47a41dd8b9a1ba413c415784920d741ac835f06b61fac2f487ff065e112c0ee87c1056e1ecc32d4129803e09241ac835306ba0d6c0e981fd11be19340a686cf0d79007e474889d0072007c09f85d500fa01cc257835906ba1fac3e38171114a22b444588e1103a17b409c81b902ae06d413b86b1024b12043d586810b9a1c8431e401f91d2227424d807d00e600e41ac835d06be0d6c3f58171003e049404b80930c9a0c9c40e88c7103e06e40da836904ee1ac4240889d10e6066c30388df0cd6198c3a881890f6e118c09482e286d302942ea4327807222743e3807306be0294445412580722274039835f06d2007c01c889d02e2120424d807d00e612bc1ac835d06be0d6c3f58125103a207c439819b11be113c19381b90466053420f879301520c8c0cc81890cd61eac1ba86de864f007c24d87eb06b60d7c1ae8359113a120401c8171024a2074439819b11be113c40f88ad114a1f1c03984af064e19340a6841f01520c8c0cc81890cd61eac36785ef06ea04c21b4c0a50ba90c9e46f844f103a12041ac835d06b61fac0da81dd04ee1f0435882b70f66173439288410e15066e470807d00e612bc35a85490cd619340dc80b3036a09dc46186b0824b0d7c01c889d0f8e01cc44580a58f8e12043d585ef0cb5007e01c889d02e223840ab809306b60d7c24d835d06b20d4c0e988df0f8e120444e807d00e612bc01c87eb003e207440f8125031219ac05281b90466107c3c980a9064e120444e88730f561a040cd43278baa109c3ff80d10f56215a052c49b06be0d6c09281890cd6007c40388c7103a00e41ac835d06a6074c46f82d10f8e120444e80730fd607f415b864d0f66107c38580a9014a13d416882b70f66074c46f8873061e09fc465873d0d2a1e5438340a58baa029421282c50ffa0c5a0b8c5df116a17520abc07d06b219340aac1b903f9049600f881f118e207401c835906be0d6c1ae835303a6237c2ac82d10f8e120444e807d00e612bc3f5819902e204940dc8233029a107c3c980a902aa055c191844306d217540dd84270ffe09dc0688326824b05c40cc82d103a601cc25781fd0756193420f80a902aa055c22b828304ee109c16c8125061d0c9e193870086d3120444e88730f561b7c15c84cb08f1007e01c835906b60d741a981d311be1f1c240889d111609b42f5801f04661eac2bb401f89360d7c1ad801f0312063c3e3889d0072224c1eb888b06b20d741b48353071a074c46f818b05a2120403987ab0d9e1f142b3865a8aef1b3c36f456780ba17dc2fa401f8f8e227401c8893111617ac136835906be0d6c1ae835303a6237c2ac848100fa1fac0cc801f037208cc20f80a90aee120444e85630acd15de19184490acd007e0cc83d705a20d6c1af835d06b20d4c0e988df00fa1fac0fe801f0c9a09dc20f80a90aee17d40bc4577864611242fa81308acf1eac36f401f803e0a0c0aa841e8ab31f1c44e835906be1fac45985d50ab21b3c3ff455980021a9c2bf864c8863112c218817a87571eac15cc77d098a10fc07840398072239214fc52d06920dc409882c50163112c274403991d200e41d580b08073091401c419b81d618f201cc8e90f8e1fac25780730f561a0414f88e1116a00e42978677077e1f5201cc49b16ea01dc29884c900e2135c47587eb06b60d7c1ac88e9166a2d0426d81af095e01cc2c287e111c613ec53a8a6115ce06b459f83e71702079c10f829f0e862df40eb86c311c2100c5a4848b092e08ac6038c1f09fa0ee446d850b116a177c240889d0f561a041d788df15f60e443078c11000e0c841f186c5185e12744768c5918ba31c428985590e9232346318c6b0a7a1e6c11f8039031e06240cc858d0ace15dc1d94039991a0e44608835b06be126c0c9860f071e0dfc27d8cf316ea0d743c288f317fa0b2c10482b719060ae401c815b189a31dc113819b1a0233a429c86270b660e5c17e81670bfa0b942088cdf0481156636288e9116a177c240889d095e1f1c1ac835d0fd61a242ee85ef103e15bc09884d1029a09dc37843b391aa050a14fc7eb06b60d7c1ae8359093623a43e38481113a1eac25780730d020ebc1e6818b0a9e0eb41d9829f00e612bc1ac835d06be0d6c3f583910d6a1524335864d0d8a00040da865b04ee02cc46186b0853f237c36787c5102603ac31e866b0312066445587eb11d2) (q (ReplayFast.packedGroup 6 0x20a205ac89d0692109405a80bb06ad0c5646e87eb11d21fc420980c3113a0c5447480a5079a091447488e7071615142a182f10c990e2e44e88950f561a04240885701d618f433486630d8a15cc42686f30e790c56052888a84d71fac472845d11ce23a441283a9074622d444e8145027a04fc24085dd0f561a04326800104d60c5447488b50716050c31585fd92da05d2135c7ab09c61aac217826a8b3b2b9c0cf807111d62d0453081e50fc2238c59e83e71702079c36184d709b6139c10f8d1d14ea1ea424584970456301c1dc8c1f11b613f428583e30abe16ac0bc8afb000d117646e87eb11ca204c41e80bf11d2209412287f10f561a04240845d032a0f340c4807b00fa21b4335856511ce1e242ef88ce88bb23743f588e516ea20f405f84810bba23a43f887ab0d022cd453081e50fc2238c59e8c6316921d0c5be81d711ce177c45a845d0fea1eac34088e911ba02fc2ef88b508ba239c573819f00e223ac59a8b4114c207943f088e3167a0f9c5ba8b8103ce1d0c5be81d70d862d240c9860f080613ec26b84db09ce087c24085fd113a23a42ce859b01ca1f522fecafb0dd2122c24b822b180e0ee460f88db09fa142c2fe47f58fea1b34414883b11d222d42ef889d15ce067c03888eb166a2d0453081e50fc2238c59e83e716ea2e040f386c311ba02fc0c9860f080613ec26b84db09ce087c24087ab00ee1ea424584970456301c1dc8c1f11b613f428585fd15f6039408245fd91d22094122807700f601f42fe878d075d17f62018b3514ea2984603800711d220941228c8d19e6347417c8cdf07c630bc4768c5d18de144c29e87870f3614cc3988d011a2a129c17e81670bfa0b9420884a51a2233f4673815b07fe06c424e8bfd06423044168839b070a087415d82b688bb15e424386390cd611740c447f591d2176c3fa852d0a2e0efc43fc6ab028521ce335801c907b23a43e888e911be12042ee85ef02f1209644e817090271564474480987c617023f8c3f507da104c061889d111604fc05247dd88062d2a1d0cd091a160be41a8834f0741059610e81b481ff23a434f80e7086503a634f86b101fe03a43b741078cd61c2a082cafb15f2041c08081050dca0b0c335816509ea1c2a3d4ca6115ce237453a84fb03591cf618782e30f4e13121fcc0bd02810c2e11c88ed0616056a0b6cb4b16d2205439e851c82d72d7c5b0851d02da05ac1fc4793844e34023c8c09302591e162e587b707051df603b88e48e6730943998c268e83051c0a281a70f1a1d023a8cd091a161ff41a8822e87271e341c947398bb208ba339cc25184e1ce433942a58d4a0a923a0c24703691cf62fd831089d31114274467f8fe219fa38fc66b04f10cce19984be850b09dc142470791be2bec30783a68e03120427b86630ac91bc629881e500da2982374cae711ba237c57d860f0d3116d62da88ec8a53306435341098a522092083cafb02122be2073c10701cd1b560d2817908250c265c081e682b30a9c0ac419d833a0b1418446d3962e238a02ac1b900a91a9e61788ec8d3722742f5888a8d330fdc188469191ca0914316c62d11c9027e3d5809e8d1320a44c1882c8cab0c4459f4653847e056c11c46518622122a291cc25184e148c3a088f48c7f31dc63c860302b104a624381288c5f1294314c41105c9126624c83410939085e10b8bfc8c4716ac2fbcc07183105663d2815886d7237c0bc836a8be308cc43145d7891622e2277cc2f11da315a043c4f3010e13ba2b3c0690acd10362068b0e8b8f2c345878133029e04aa2e0cc6316ae205c5c081e70d5a2d4c5b484ff183a2df461981d711b630142858c190b5516de59f87428b2f339c2c6cc6b0df90cf6146828903a20cf22bfcb7d03ad15ee1888b3f16a515b60ea82828923298453a84fb092106d60ea81b48797197c1e543c9879208aa2b3c1bb0f21027e12a809e87ff316463583ff0c5232022afc7c90bdd0b0e30586090cd60b0a0a0c1410a91156644e85068aab23bc0d8849d045a2ff2290c7c7119a22cc39144cb8932127224dc6930aa9115e35286b0889b1e2c35f4431865e1cb20bfcb5f02fe2d8200fc4af003d107e2af814287571a7c38a4369914a224a1afcc250af6309a1aec43509ea119a1adc69b0c45007e472801f11ba01cc2c2434d86b604c2170c277069a0b821adc14901a50d662f88529081d0d4e01f844c866b23742db84350669073e57c81cf11bd0cfe3e088df02f2113c33b8293067e121c1978654866701bc26140ad815a23a216ac7c105aa06720e7c3fb039d0cc61cb8690803f007c47342cd85fa10442eb41dd8c0604d40eccc77054631e20e7c3110d1a06b20cec6530661066e63b8c790c061c7c192417388ee19420abc66b0311039e07386b0825717042e381428253014c02782c509de259432941238d4a05e2086cb5f16d102de16284c2815b22fc015401f803e239204fc597086e0b3201cc7b70e2d00961998605016e18ba00fc35906ba1fac2578073113a120400f82490e9e1d3447487c7004a2074464887110fe02b401c88e90f8e076201cc039012e024c3268609036a09dc0ce86b10256049201cc17310fe21c440f88c71192207447487c70e9a1d3c1248481113a01f4257835906a60d741af87eb08621af40a686990c9a237c0da8277039e067421386b10a42) (ReplayFast.packedGroup 6 0x11b601f846c88c706542314047808e18021fcc2f307f1020e23a85dc80df01bc041441b8e9a17d2115c41b0455107e18c841e81cb008c474852101c911be3578d0a815b23a429680ac87871bfc115430b8fe6342a0ebc30b111d01e603c846682830f0c0eb40e581ca01cc47240e591ba039405f88e90046123c257802301ca11bc3f5813d032a1eac46e80bf11d22394372866b00f601f424086810aca239c3c681410c9a124c3e380010902239409e87ab017e23a4459865b0169124e24087ab04a20b1434a889d0edd123e45987c70e5e23943d5882b090204fc32d446f8046238434288e90f8e239446e80e5017e008c3f58077095e238424085dd092623a445f87ab0d0211bc0cc80bb08be107c0a4842f086209e433588e70dca16943a0446f8f561a0447084810bba124c47488bf08b611bc29685270f7a1ed4366841f093610bc13c864504f619a4247445f91c214b42ed845e891f1a8418e843288df238424988bf08b613ac29382c504a21a843c144318d5210c2149cc710526315a22ec6fb0dba0b02211c4890845107e366849b02610c46188848288372cd437f40e58046239403b87eb01ca237a208c7ff1055039636788e90e5e1f1c459889d0ffe120416380e50262147c29582c5084e1dfc3c084af05bd10363cd8652859b129c25282cc87170cbc1c543d98e62339c6808cfd1a2a3444092c4a702490ea624782de87171aa40e6435791c222fc24986770a5e116a1a4c66b01f10cfe3f088e2867730c44764315843a18b2185c7dd16d10b9607587c50166107a151c8df15f6183c0d842938f2a3132084c1090aed076e46388350cd2076a13dc2c506e21312135c48d067d098e29881e500da2982084c8df0cee0422117c677052505a618880050e7e04ca092c2fd094a059c208821905ca0782082cc63033608bc6428c2f0f3623b43988c570b2e16ba07dc47f0f4a1afa074c50505ea2d245ab88e108062db466f88e719e623a46318b3d0e862e0c0f386ad183a30cc46d8c5b18de144c3c385c116fa342468581d70ffa0d44602819b18323214617879b061502f605e85488047008c03988e480732294337896304f600e417140bb8b52185430983be8047008c47487eb017619642598657096203a205dc8e90f8e008c3f580ba81d30c6420940bb91d21eac20d865f0f562274466872302d20c3c41886c50d11008e2578022814b098c2e6860a80af156c2ba8142804723a43e38c8d15ce067c03884d711d62cd45a084db14c207943f088e3167a0f9c2738b751702079c10f84810f56239467988e918c623743f58d1d0d021fc413588e116962d4c052813f027a04ec09c8d49113a223444588a5115a0f5c362802300a6138c1b0851d085e02ec5b4823316fa075c361835718220f8c0928c1d0a0a1ac461982770fb2236c02b8d0b0a161ea424584970456301c60c8cdf0b55008e463889d166a29840f287e111c62cf45a988dd0fe213ec3d58681191a2b9c0cf807109ae23ac5a084db07ce139c5c081e7043e12046318d1d05f2337c074889d166a0cec10082d100ee01f432681b903aa008a074cc1107c603a4282851d16d22df40eb86c3183a30cc46d850b0b563064603822b092e122c03b87a8814b237447488e501f617ac2f486cd014a157c061856f0ffd03ee13588e10fd6237447288e90fe232345a583150692227444688a51a9223244638ae7033e01c44758b35168229840f287e111c62cf41f38b751702079c5a980770f5220545be81d70d86122c3d5868109ae136c273821f090233cc6318d1d0d8a03ec029857909c60d8428e8663085e125c1158c070772307c46d84fd0a1602ec08288a50a46337c168807b191a318c68e82330f2a2ff41e985ab1a161f642fa8131029a0e8c326410598220f8c0928c190d6230bc3ec88ed1a16337c1ec40fb966a239413588e1169623a43f588dd0fe2323418a83491a9222743628ae7033e01c44758b4114c207943f088e3167a0f9c5ba8b8103ce2d4c03b87a9102a2df40eb86c309161eac34084d709b6139c10f848119e6318c68e82f919be0a8c3f588e911ca1eac34088dd0fe209ac4708c8d16960c5459a88c9118e239c1a48d49113a22341eb86c519be0be403e807b114a2b9c0cf807111d62d0453081e50fc2238c59e83e716ea2e040f38b5300ee1ea440a8b7d03ae1b0c2458a7509f6135c26d84e7043e12046798c631a3a0b441c584970456301c1dc8c1f11b613f428583e3044608742d583d317fa0de438080230f2a090c0dc885701d6032404986f70c7a041439e866b000e103407d42a398220f8c0748c1d09fe1474151435784660b4410082b70c9a095c1ab433b86760e2a05dc85701221b7c37980ba874708040ea82b704ae0a2a151cc33092e236c115850b0c45008e53081e50fc2238c59e8b530f5220545be81d70916125c1158c071a3a2b9c0cf807109ae23ac5a084db07ce139c5c081e7043e1b0c60f84fd0772236c2858c8d18c60f8c2d583d317fa227424087ab11ba0a2c0118283056e016412b87e510ae1afc37a82a3105204cc2ce438b89021eac5af8b610a3a190c34a80eb0ede1e543cc867b11e90d5e0ea828c8693120443a8883016a0f3412288e7113a1eac340807b00fa1e2442b80eb0d7e1a4c362814309c60234048846f085e1bcc09880bb8146))) (q (ReplayFast.packedGroup 6 0x61e59a8b3d0aed05963e685ee82072da40f340e98d5a14c2072c2e711c1017e31c85470585007600f805f01ca0074033c8851102104a02fc8e511d223842ef85db11c2061c2ef80e5133223a445a8d49003a1f1c44888c9118e007c47487c711c2177c47288b500be120405a806680bf337c68e88e90f8e2dd4470840316922b9c0cf8071166a2d045ab8b6d06122374307826308e61b4c59e87430afe1b0c5a9800b09ba087c2ef874918c6266464688b519e602fc6088c1d09fa017c03988e480bf120405a80e916ea23842018b4915ce067c0388b3516822d5c5b683090d86002c26e821f1822307427e8d1d11d21f1c2ef8c8d116a1df43d48521180e0ee460c84d704720c8457d86c509a61be42978677089e017c41b80ff0b2e16c2074cbfd0c861b141f184d30f5630144308d091a1603a441d84d70ff2313420680a50eba148434387050dd21af421f8101104e093a033c74d0e9e23a445a8077095e139c268869f0e221c343e140659866135a00ec8e711ba061c00e88e501ca094c1f680bf00ca089410e8863073a01f403d87ad0f1a12040b287410c9a053423281030dca19ac13c80610d79019636280e511d2238403387470e9622fc35484d100ca1eec3894067830e0074072806707c62dd446e860f15ce1bc423986d3166a2cf43a1857f17fa30146088c190d4e318c4708b49033e01c45a18b57102e0c2436183b9096631bc29e800b09b6087c60f84fd09ae144c646879b047e23941f6874f0e9a05e457d86e90a42162c1ff815b003e34743b68c8d07c62dd43a1857f180a304460c86a70a42162c1ff815b044e33cc680853911c2100c59a88e911ca23743078b4915ce33f431384a705fa07d431484a51a2216cc6848d0b06a21ff43fd819b0942064c03988e4832729841de820900ee29d2033c8dd003a23940728253030e02fc00f83ed00ce0e141cd822503da218c03e807b0325019e470806719be2dd446e860f15ce1bc423986d311c22d240cf807116862d5c40b8309166a2cf43a1857f0d86002c26d821f1822307427e88e5017e18b43be87a90a42301c1dc84d71832318c68e840319e623a41f68c8d110e22d430f8afb0642127419d8c5907fe12cc638815b0a2614f467387870f3633f43988d010a72189c25382fd03ea18a42528d11095e0c520c9c3d50f1a064c1d782ba80cf23a43a3874b117e1aa426880670e590c563d5850a85271244082c403117101b61048664803b061c32288e10bbe352447488b50f8e0cdc46488c7103e206c4028d1d11c2177c47488b511ca1a3c3e38cf319be239c5ba88dd0c1e2b9c0cf874d0e9e05e457d8b030da62d240388b4316ae205c1848b35167a1d0c2bf86c30806002c26d821f0e92318c1248999191a02fc1f184ff020a2ff460283b9183e135c0368a6109021eac0f280b50dd20ff4290804b081618e41e9866b0c1216ac04b80a31a12342c1d086bd0ff2007403080a50c9101b65ba88dd0c1e2b9c0cf8afb16061b4c4708b4900e22d0c5ab881706122cd459e87430afe1b0c5fe8c050772323418a806d081a29d429080810dd104166798cdf11ce2cd46318c8d11ca2dd446e860f15ce1df40398a7514c2120427d83c9016a301c1dc8c1f000e135c11c86a70b5623bc2598d091a16304414983510f2a144c08246458c8a2382072c01f01c9191634285df113a1844011450b8d02142c46e45e18df620b2285c3a105f2047401383490ad508e666f88e719e623a419d84b318de144c29e8238893b0f8c24e440d98c62ff4206816d0a161442206cbfd02da162c25983ff18de14f420640f981f21784400464398222d244708bfd1011185647487c7089104163c38c4d02090f560a2814703e21d02034c8df11c223a4297806905570f6c155846083f707ec0da41878c2a0f543a787eb030d187e470867711d214bc06f861e8c5b01cc472461f8c3e0f6a311c5d90bf616ba2c5cc1107c6132a224c8e111d222d446f852f05521ae403482ab8116162a0c3c8e111d222d446f852f0cee061c03487d508920aaa30ac3d50e9a1d3c0bc88de8c27012c19242b18f5610bc15846018f3e21922facb3d0e85177634f87ec8bb722d434743fd8d8a027a1eac8df07aa23941fe88e08b1710941df858b02850f5600f802284731e1c3cd8731047234040ad853907fe0f5424e87511a2914865a4852111c1175e3d5885a843308640f045cd84f210dc1d945178c6e176c28b86088b2f050c2cb807506191706257866b0ac909ce3dd82728b7b12543ee81408b5f09541d9447f84ee1dd4146444d88fe11322cec07711c9165e12a8569088a0972058c0b1026110263ed84088af31b0c60e422384460a2a2bbc48303ad15ce29783be83eb07d411444778bc2181a0b4c4770ec904360b4810c8adf1d0c2bf455f8b7a16fc47a454981020fda298cc1d0a4f30cc2584523817e1aca290cb350806175a28fcbfd02d9142e2598c6e82db0f4c1f186a682d32d2c470816d02d22052095cb0d02562c3a273c6c7095615ba10fc4e7043d06be0d7821e89e3139c27844eb835e13c210cc167043107d60b381f489af236c28544b391b63172258c8db18b5072e0e588ea80e301c447541e79706079a24bcb1911c50f5e47488c107ae238201cc67d0071124e4c387c4858706a4161448f8ffe147a1a9c04106a5) (q (ReplayFast.packedGroup 6 0x30141dc84d7017601cc47240bb86e21eac21784e319be01dc53a829302da12cc63785130f0e13ec5308b3508061a040d882f9041101a63cf82c4803b0e9c04786bd11ca034c43c8885110e22044cc874f0e9a0924474801d074e023c35e814911ca0fb443c8885110e07fc03d832d00d20dbc473401d879e007417f83010c99007622588e9019623840a488e5108e00740cc896d00e60dc42408175017601cc1f686c9040a03fc0d382c50f5615da05dc59d065e03fc16280ef0aea1ecc26082b90856025c05d860881df0b141b884ec803b239400e81f700e6139c3d5842f06e2138c315880b07f9007606588e507da23a4423844b11c216741b1832f0c56007407f869701de01cc47240ef86e219d416282d5028610ac0bd86e108ce202c46f866b11ce218c15880ef037a10f225cc7ab085e0632034c8e103a6237c3f5821b0cee01a2047c6bd074e21e44428887110226643a7874d097223941b886cf011d12e609e86bd11ca0fb41d3888511021d3c3a68371065e008446f8523090223a425c80610f560632047c073027a05241f688df0a4619ac03d803b065a12043038097011e1cec4748847079e074c197856501fe160a1e7c30b11cd034e27286bd0e9e1d340a480d2874f2374272874f0e9a1af40a480d311b90e161d38104838714ac0e14105820a0e121cac3cf072a344a063c0c70a4115a62de88de80d701ac389406f886e01bc25e454f8c1e237a1f2c3e50a9d084647488490c2903be108821301dd05ce2f9817287771eac1dd444784aa097442a84470ad1190e0fb83e906c518ce36d86e70e2d15d63e0886282f710ac0bd44098fae1022260c4c109890fce27b86630ae908660fa83f3043118c641f8831105d187e02d86468c3731dc3ce8c788beb1eac2d545e78bce007a2f7c52f0b61179e34b87648bc7237c57c841907c102e605c80af08b104ce3c5813289ff05dc47341cf839e122a013c02711b90f765a58b5286f7063c1ee837b076913f627e84ff0eee3072072c0590b5203922b6c48d0631091e09682470ad916f642a87d087ef07941fb45bb8d8a16ea228c1210b610436086857e82c3157c0b042f796ea0bdc2bf43e196061b4a0b7c13d0a4502661f0816e8117022c04c82de832f22cc3a48894832306440cb88f2885323a4214899d08a116ae21d86308b2f2d2c115452996ae2db2167cc1107c614a2148c2cf05220a2a132c23304c903ce424885e804f009c08e80f280d701ac38e414188fa05022c5cb35073912e61978518892b13d421b8466884720fc2194347876e08dc1a343cb86da0e441b14347879a0eb201bc8df023a00da10ec1bf03f506161b6801f06c505de1a38185097205dc2c588e90fd2233418583ca828313cc3c58422800b06b459a848b03ca08740c38495028205fc28e8005024d162e1a388dd0cc212e424088328b0f0b4415b457781960624335857589021c2a18fcb0f161a2d7c5b0817f0c960c7a2b9c57311d10c6e325831a800705fc00145718f1a04b412381b5837a06d2298c07300fe161224dc13500e6239209ac5850cce12044b882ba8007100c28e88e1000622a409a4253832e0e34129417d8f92126a08ac55b0aea05f41d9411391be044c485811485ef04f459a85f4807b0de441d82f711b900ee44e84810c1500c6018803b007a23ca232c14508c91486096841708c9110639385e282f711040bd45198f8e211c411448591661ee44c3888888e314041bb426991be113c42a826886eb1d3c1ba440584ee1aa4145433d879a0cf20d1c471090a068a0e7c1e5039d06b620281ad11b912261f283288397072c5868071033e2b9c5728931161d086e4c0861e828305040ebc21b03ad0f6610d83d8883f179c24441ab809206aa01fc03f083d142e1b788e68223044446f409d813a237a112c1ef0449126e3a3849a83fb092c0fe401d8fd600720b2c74d02c9076e44d81da843b087419f44dd827a062a009c0170026049a00cc01b0032049a268c6eb17f912b641f85708573130c33582b884cb099414544919072154416040ef81de23721e8c3d100b9102e29282c4839f073c2054489919a12b2198cd111a920cc20f4c4170b0d06ae46e81ab107207a2237c72708410c0e1628143091213b2087c30311d100de01b810e88c3123c0a141e98a3207a2218c85111a1101e23d8406883f211c218440d80ee2392205caf911be237457284190d310c0e3e5884906050a1e13b86a9050d0f961f488e487b3075c2bf42098a6608221eacc8302b50f262e3822a813b046404e8112878b02a422c412599e633a467e85b31a2e04920fec2ff03f90636335818d097d0f0e59e80e116b2205a0afc0a90a5e057a1dec4810f561dba0ebc1e509922c0c3698b3f0462075a1ddc7270f610e761d385bc870b2d2c1e1437788de3422099c7bb09121e0a097cbfd0b15049e5868b0f0266237420c88df025e049a144c2890f821c4a088c11d006e044219dc8dd04ca152c44f431586ee0eea185c6c510760dbc42642e7916a121c31942d78e4a210c38c42bb8f5610ec25e424d849a107a129c2d7078e0f920fdc24303f5068617a850c82df06840b7423b8b961182023c6a5008d08e606b83f106c5049e093813482df0f140b7422586e6074a10ec4730da6186c24b420998c60ffc29e815b04760f620c9c30b1a11) (ReplayFast.packedGroup 6 0x8a41fa88e48477156c11d44d38ee6237a142c5e505090a1e39582868737257c1cd401b80ee239200bc01b002d0abe15788e8846306bc11841ad835e06b20a4c14911d104560628114835f02040d744a5908e134a238c06b01fe050a066c0cd0da50b3e5fe82ce888308ac28f437788e2140c1bb417782ee239a1acc5f906b10ffe67988e918c60ffc24f815b19ce33f431384a705fa07d431484a51a2216cc6848d0b08821282264c00b09b62cd40e542e78b520b9a074cbfd18220f8c07444b38e4e1c22167cc05059d1216631853d042231ba1cecc630a22143463782fb189a09a2131c8490ae50846108839d04c50ce619c861b090912c65af8b610146192c2d7449d84aa1ca40a144418ffa0d440cd423b91c2342c0c982f90e4e110435887b70fb21f6c11d44858abe170a144cc110af21212028c051052e1caa143c28705110a1612e87190f820a1219ecc07183216d214ec3e30d6d0a6e19e829d0535028e5b080a316bd122e025804d0ce51226029805b0ce512161f1852687a72ff428f83d304c50f2e1e5815a85bb19ac16e448387820eb223bc0c1079d1126459882a855b13e427b82ac88670c440f240af96961122015c8e90d52211c21980af005511ce23284030205119632a846483a707fc0e9446d8d4e098a232cb4b16a611940f34269980a09a2224c655089111a632a83108053237423b80290ac90876178821c83d307fc0f4426983e209a2232cb350ca10fee36e85e0810f03ac0438142811b02341794337866e007444a42f395f2237c53a8a6109f60fec179444b87c6132a1bbc5010ef614241bb444996a6079219ac8dd10720cd20bdc2eb02f510f611b8488885f23a40b2442b8f660af43b2415782ae101a157c8b5055d10a627d81b487cb182c30385830ac90bce53a846905e50f3e1b986428797318c1ff43b980ca0e7410d43a78102178c573408d95f20232134c52704d20e763bb8c188737120444e8437085e0b920b4c74f02d10dee0bc824e867f07fc1c88238864304f41f242f38caa1a340d742e387d60bac1b1408181021b4c24b87ef07ed0b2637586b083cb2cd42e881e508062d2c328428191ba0de407c426594ea13ec1fd41d18502121200bc2d1002e074413242ad855a0b8c44842a18ca21a740da429b8a8e0a6c15087e68563075c0704045808a1b4c24b87ef0a9102360468b03092e178c5738548852706bc32a8ae70832153c572408f8386075c26d80e1011d033604680cc84d330d42584263986a12ca10dcc3509ad084661984b284131b0c27e41f18d86307a0f5c6ad09f9079e5b581e683cb2dac2bf41cb83962d02005c1cb001501c60388b4083af01c45a141c380e2002a0d6c1ad090506d60d6848a835f06b459f408183ca11ca024c1e50991011604084728083237c0208049008a21241b541ab8ace23a20c3c1d70b1505f610888de82f707bc1e5417583e215c20b9c1d7073905263e781c281330e6c04c412583d606d208ac2f308c900f61b6803c820b1d3c0b940ef85920dea069c6cb02f900fe020803e817301140d540a3809a187a04dc3f511c9023e18481ae80cf1b44033408d81021322033c44b08d900ce4708b49080614a2010c6390281007627f88e90042023c00e814d11ca0fb41d38879110e1d244cc824900660b443488863095e01ec03e864d0f6612040ea868100ce05bc145866b04ae180431e40678902238429685170d56050c473878d0a9a21941aa810b085100ce4748033074e023c00e88e507da221c4cc88470d8a019c051807300fe1204304871b0cd605bc4708517073218e43d585890765008636480331a3a034c573819f00e2002c1d388e507da023c131833f1686136c307801d029a2dd44428887110232343a48c630e9e1d3459a83c30612087c039807700f6298453a87a90d76080427d8481030e2ff4608857f0d5a301401083e309fa0ee460c8afb0e0e135c3538105096604bc63783ff0a2614f40ad879b047e089c66f88e919ce146468180a30a72049438d866b02de23845a4840300d900ce00e814d11ca1cec12483a7003a053404788e5110e02e41f680bf10f222144cc807300fe193428581d306c61fac00f86970066239c2a681bd0d8a0eec07f83ed10d61204474863d016a19ac0a1816f011a026c22f40bb8bfa045205cc14d05fe1932047c01d11ca0e9c43c8885110e1d3c3a680bb11be23a42958855084a0efc46f88e910aa113c1f6807302f2023c05c8269027a0b140cc87ab0aed02ee46f888511021d3c3a686c50041023e46f88e10cee112200ec879110a221c04788e111d205243a7832f011e034c1d387490e9a1d3c44088850d7a007405d88e90ea62bec077414991be086c33b8849089103be47088e507da098c19f8b4915ce067c0388b4316ae205c00584db16ea0c2410f80bf0c5a1df43d485b70afe1b0c27e860f0526301c1dc84d706e213ec5308a7519e623a468e8c8d18c61eac21784e3166a100c2408681000e12e447382f90b6a0de4259802718de18fc289853d0f3608fc2998cdf0e6208246808d15094e0bf40fa8629094a344467e8ce702b632046358c57189a1e546088321093902ee47088e504c60cfc5a48ae7033e01c45a18b57102e002c26d8b750612087c3078cf311d234746468c6317fa1b34356875309fa2bec37485b70afe))))) (q (q (q (ReplayFast.packedGroup 6 0x81429f82b3050e031c0498035054e00ba06cc12b18220f8c5ba8bfd14c20124004807709f629d40c480550bb203340eb81c309d61414474804f009a0be447380a304e633cc1f68d1d04e203643e38ae719be2be4179823107b20f9c6468103180a0b3c43783b9090a0e74105879b0a6622ec68a82cd1a2233f467383cb025e0cdc2cb405583120024181824507da0f3402a832911cd015609588e9031200241818165019609cc1e68245089e215424087ab003a227447385e706de0b8c3628205040e076c36787c70ffe225445688a5014a193c38c8277080a015407d814d04f6027a181c8e9079a09141f684150aee1574473827b0a861514178864c84f712043d5801d113a059407587650de609ea0e6c2c70d8a1b3c0e686a3091d094e3dd844f08621654029830282131eac0828108801323842ef8189025619dc21788e90d720c1c42a800903b61b143e381790c621e120c4c3ed11be094c22284830d6a19ac25788e706420622241c8df11ce03621cdc8e90f8e00aa0c4c4810f5600741cd84be81b31b14026819507da23a42bb85191072036446e84af00fa01ec0c4878d068e115633584810f56007444e84b905c9111646f825311ce0fb4083807d00f61e341a3410789021eac00e889d026a03ac46e82c5020e148a1a6c43708890c4647085df116a17f422a40bb809a1b1447085df116a211c05d41fb89e607ea05cc8dd01720d32129c8e111d21f1c19b41fb88f6156c0cc85c10311065e59a8310825713fc09588dd026904ae47288e70256227400e84830f5612041f6819706de032c0ff82e30316094c2f34197858e0fb424088e901a614240cb88df095612e4291412b91ca120c47383cd113a00743d5848102560dbc065843d03fe141a095c24507da120c47383cd025608742a2864c8257323468e8a61090601dc53a84fb026a2b9c0d7801d11ce1eac474855916962d4c5ba8bfd009202040eb81c309d60f9c18481eb07da337c44e8481189a175c33880eb05ea1a4c67984af00f601f4340878d0a3a07ec59a85d10c9a06d4602839d07f222e40f8878711be2be428f86cf072a12143ff83610f3604ac3bd88bb092e145a283c5e705c511f604b847c8907238444e801d0a0e23a21dac0cb06de007c17142e78a5e19dc173437d96a60432195c3e911e60cac1da425383fe08f41f481df0abe032c12981ff047a0fa41d8832b06fa23cc1dac2bf031e0ed21d8c3b1090515de362884c8ae70fe43264571895e1a022b3c8df11c219dc0be408d89f629d45308b3d008a02322afc2ff060219322a7c131065e0d6a2a4c8390949135e16287f70a910a865308a7504ca0a82238c3250a1a135a056c02b015a0cbc23844d799be1dec33984d6808f011c09845498cfe0b121ddc7ab07761d842c4453d97fa30140f8804d01460be445c853b82da0a6a222c4f5088913a627a84e888df08d43264445888a11ba287c2fb0a1e0e2a29cc43b0b3114d615e85f08a5316240a1415580fa193420b81548a4301c40e1447d8f5611f427982b88a2f09ac1ff45138d9e09321b4c89706d114260698394839f29840e744ed95f2237c5308ae707ee1422135ca6114ea09aa132ca6104c9135e29384d68837180c276438b99be239c67988e907150abe367841b0261048e46f844f11d21f1c42881050e8a048c157451199e623a46318cdf0a22239a284c6510d1a14220e7ca7509f6073a076c0ed0ec514462428c5718d60e2a19ec33d18ad142e631848503c212ea198ccf319be22ec47488e70c7e0e8437e8d1519ce337c47388e919e60e8419844b3886e12ca181c4af06050d066318c1109420d0403643df87be1bf2276c1d9024d0e2e3c3879b117614dc25d819f1a12342c0fa83510ffa056c0cd84ec84b3237c292885c808723a446f88e1060e052402182588293237c28588e081c723a43e38149116600ac07184a90715142e2b4830702f11426530842884d713ec0d8400991620022117c8df10a209ac117429d98220a72044c08911bd0ea627985648433059c688821881c7113c47487c710a2052445986a90f760e2c38a83a901c60b1212cc8e90d4a23a412c82af91d2215415744998dfa0f543018499093d09f646f852f10aa113c33b827c874f01241d344a7916e20aa198ccfd06610e560bc84148663125c1984337913a177c45a833686bf30445fe886f059e0a6a10cc39702b6086217ec35f0c8219ca14dcc05073a121425d411f99ce12dc31384a705f9046e423844f02f219dc2f74119823a046408f811b0535002e1ca800a817702ec4704503835a17421a0c60306810f861f080808a03347425344fd8cda19e447a44398d8a10e20cbc89d0f8e1ffc0cb437f86fe08e21f0c69d07c10116022869d01990bf60ad81f505fa13de29b8cf289db1bf42538ce70c4d0906673824089b730441f1850489af172425dc7870f3614cc45d819f1a2a07d4253815a8947128c6894227844e14d225bc2271a05125e398853484831cc4681422998e2321a0f0cc6f0a21072e6378c868387070c26d419f9a9214ea0b3cd490975056e6a484b6801709040e5819f16060fdc24b8b3d07ce0c24437852718de32143cd87311a022d4c2e88c0518321a9c62b8c6b1902056c6738cfd1a2e0e5c314800b09b613c40f582f50a1a1e1c29b82fd03c2059c6b941e183c2) (ReplayFast.packedGroup 6 0x1ae42ad8447093a0e643df84cf086e10842e28784806b033401a82c711d201442f4851280a300d44748009089100d601a88dd026900d647280690466239c01a80cd010a23a4168884900a234740ff80cb06de11bc11a81df031601f403d809305de031c1b18275026e02a41c6805d11e60b84145405191ca01a411988e705a201440ff80cb06de11bc15b82ef06c6097c00f4051819a0024473808516ea2ff4530804901f20e9c0eb81c309d6239403b82f307ce0c240f58af904ca036c5a58b53021a30140f883b900d208cc01a8cf314ea0b4466f807b00a2062c06283a30191014609a88e500f61b3c27d8a6100a2037c2f485eb04ee0aba028c8e500f612bc3678bfd180a07c400b823309f632345ba8a610f56227409a868115ce037c13b81d50c9a053435e82af111a0d841eb877b00a20a6c093844081bf2b9c5fe8c0503e2239400b823305a232345ba828b05220a5c14a825704b6049c15b822b040205b40a6829b0d7a0d2c011819081b7033400480f901b501a600488e7019a02144748b7517fa298402480f9074e075c0e184eb11ca01dc17983e7061207ac57c826514ea0b446468c4d09021eac44e82f501b62d2c5a9810d014634740ff80cb06de1b3c24984af00fa01ec20b8363003e1a5c338834502d209243a686bd091e05e40a6852b081e193404b81d5057201a414540a397fa30140f8839d026a2b9c6268cf311d213ec66f8a6101be14446848d0b0146147a06dc89d11d219dc29788b5020a055c42480db0fa605e422180c30355037e5fe839d180a07c414d84bb0a3e13ec6318bfd14c2313409a826915ce1724068c41b0455021607c80cd0012238433b88e9060e238445a852f0bbe21640be8849032e15740bc8425086e110c36680df01a210244298085100a1c0a07cc0cd11ca239c5ba8009017e01dc53a82630a4623a4257807d00f619ac42481e91a3a03e457386c5092103e66798bfd14c2012427d804503ae070c2758b3507860c240f58b3d01b223a43678c6319be32344728203005e30140f883b903f6147c1188b4b085214f445c820702fe005c2a3800309022274362816507fa235c3ff883b0bea03e2131c0cd11c219dc0cb87ab095e1a02118c8490bbe14bc45a83bf090222741f241fb97fa30140f88cf319be0a6c3bd843709ea119a066c0cd123a2392066c0cd11ba04d2066c8df03f603340048523095e23a4240844901a612e43ff41fb819a002447085df094d0336472891d0199074e47085df11ca176c47440cd91ca074c06688dd0a61033646f8a6100922bec1f081d711ca239c00480bf0c1e01dc2918a7504ca2cd433584af00fa01ec27d8293031203341e1847303f634741b7841703d202f4474873b0c9a0d8c10541fb895e2ff45ba8a610092237c57d83e103ae070c27581eb180a07c41dc80d9166a183c66f8c8d11d233cc0fd420b908e1b1433580d909021eac44e801f097206fc24980b3118617320fdcbfd180a07c427d8a6109021eac09a858915ce0be41c2853a83a7074c46e813483a7074c36288e10bbe237c05f84af11d20c440fd884704aa0ecc34087aa83a7082c46f88e511ce08c468e836f03a60bbc176864c84632dd447280770012337c6468b35023d082e46e8134840f313424087ab0b1211c208fca610092237c57d83e103ae00cc184860f04ca19542b78bfd038613ac0f58c0503e20ee41ce878709f629d4470840316920a8445c816d090a1e6c08f820589f623842018b4917fa29841e5813515ce0a8a06dc8e910b2036c0b8419791c2177c47488b502ae015a0c8c19107a10336066865516ea07941ec8ae50313183c0cb40fb80a6030e2ef82e6809b11ec27985a680130134466800881470d3c3fd83c88123211c24e404d80120244026888310fa21d42408811016901360488009110621b40c4800907de030c47288e7009a08f41e683470a8a0bc4326404d81220134027800907de220c43e80c311ca01dc3bd84fb14ea323468e80a310ea22045ba8bfd14c2012462685d7095e120409a8cdf0d262b9c04081af03ae0f9c0e184f1061207ac17a80fb08aa148a07dc8df15f2176436783d9091e3014163808308d607c4631839d169601643c3822b0a3e12141028245079a0b4414188e904ee212407d4205825e1e6c60883cb092e0f8c67384b70c4e0b346888b3500da13320c4c8dd0cce10ec28d883905a6183207dc525084d0246472809111ba14c2048c0fb01860024441888110da239c190836f0196175c34a87ab090212bc162812b0572025c0484107889a04aa07dc00911ca030c441888107de239c12283cd01f6237c4288107068e1514178864c820f175c25787ab0d2604ac0d184e302f21b5c37982c081f709141e6810700fa01ec3c440c38186237409a40c38012220c07d80bf0186159a07dc6c5001222041f7886d110621d407d88e9062212bc3d588e90d02050c34a83bd013e1a7c085868a82af098c474412b8bae12043d586950a5103ee47085930332055a06cc47b0751015645c831f045500d615f818f062900be2198419063e2b9c281400991ca05dc00488dd026900260c4812b11d2215400483ed089e09cc12283cd00aa0134473830b01b2032c0b282eb087a0eb436288a30ac21b3c24087ab003a123c3ff82e50d7e179c0a584a90b1e19ac171805900fa)) (q (ReplayFast.packedGroup 6 0x2cc13c8437093a13cc385404d802e002409f804d11d100b60168749113a002409f85d5116623a2016c89d09021eac004813f005a237421d86670b2206a418282550d8a14e2016c8e500ee00b468e8c8d11be183c00b83e318222dd45fe8a6100922bec1f081d7038613ac2828b3507860c244378065167a318c13281350866010460282cf073a04bc2428c5918d60e2a016c8e500ee002409f88e90f8e323446f860f017e005c1f18c1116ea2ff4530804915f60f840eb81c309d6141459a83c3061221bc0328b3d18c622742408a7504ca13ec09a843315ce010460282cf073a04bc24283cb0f3608fc4738cdf06de339c67984b70c4e33f429b8167005a07d46848d0b02b60d3c3fe87fb072e000c2d9806d1696027c0a7805e809b238444e87c702e20cdc403881f11c222d405d84e707fa1af429686aa8083237446f860f15f613ec53a8ae716ea298459a83848073121c026402d844e086200bc01711ba12bc2c24017802e060c0044017801200b409e80170e92227409f85d5116623a200bc7ab00de002400b802d027a04ec09c88e511ce01046268b7517fa29840248b350a4213ac038813515ce02041e1830903d60bd403486cf09f6030c5a58c8d05a222743d5807700fa19340428039037200040ea8c05073a0a2c0f886010a3a22e428f85111a3a055434b8169070e1182037c4af0d0101a60c0800880832394168813b02720804119886304ae0a2c0ea864c805b005c016835711d100b6004802d028a051c00b88e111d214bc24087ab027e212447285a5048a0b44257807d0d9e19dc32681d50b12239c020806911c20f5c4348247051a18040724069855615b422d4041846e051c0d3878d03aa1532016c89d001204fc47088e9116a1f1c446874d0e9e005c0bc802d113a002409f88e111d222d43e3888d002e1d743a7874d02f22384474852f09021eac004813f0d9e19dc02086bd0d720d64037402d91c223a445a852f1092109419b88c902ae076c44e84810f56002409f86cf0cee010426b86df0d7210dc1ac84bc802f002409f8069027a227400b87490baa22cc474401780120604004802d00d223a40618b4b11be04f44728c8d19e6318c5ba8bfd14c2012457d83e103ae070c2758b3507860c240f58b3d1a3a183c2068a7504ca13ec09a843315ce301411581f10772147c1e9839d090a337c288838b0a1631346358d091a16005c0558c58818704e4472815102a61c3c326406991ca030c473806911d20c44004801d113a0514257864d043a041a034cc8d0012030c5ba88df14c2012457d83e103ae00cc18482f717fa30140f881c309d607ac1dc8b35028a24dc47388e108062d240168d1d0c1e0e742ce8a7500d214c432684fb11722b9c10e81b10a3e31341e584850f3608fc67987930a6e337c1ff40c391ca074c03b8cdf191a00b4470868516ea347459a811e805b237c00488e706de239419f802d05da1932005c7c7001502ae3fd800304d5010647086770082065a051cc6305f61722042ca6114ea13ec0da406995f6237c27d82a0801305dc004405d829e188a002c0050bf6061a028ca6100a1014e1bb84c1086e130421f877b074211ec08e83490985014627d802e808323842ef86cf034a020c246887707b5002600487c711d10026472891d001100e65a58a61010229d444c81af06f900d6470867700a1004e0d78b52801710542ae856303a1002600480350d8a03344728077039a094a004c0cd001223742a880350d8a199c0d9833510a2113c474849d095e0362004c05d019a00d41f18c1119be323447288e716ea2ff45308049014601dc53a88e919e60024474836f095e1ad403e807b082e02f439d864d0472082a004c3a705e6075c1f381c309e20c24282886f00ca002c22786cf01962144362800903b622740b287ff095e004c292848f0e9e18442ea80ab08b216fc01c40138d8a0eec0488041101a0362005cbfd182221bc57c84fb11ce318c42886c507c62dd40048a61189a01a424087ab026a03a45a584af0b122b9c02981e1096230141678787090a315c3cd8c6b1176002c1e580850df9002e29b8ce70c4e33f40b381f502b60e5c6888d091a160e841a887fd0026066c005409f8d8a0cdc403809e80172cd400540a3806a033406188e880d32144240889d0211017601a83e318222dd45fe8a610092033400482e915ce02040eb81c309d6141446e8d1d18c621443628cdf191a239447384fb11d233cc061807714ea22640d783e7061221bc032805d00d232345ba80090c1e148c0c4866b095e0794068406995f2014c60282cf06be12141088d091a16143c1a780e718d6171c62c812f0246165a02ec03507c630445ba8bfd14c20124066800905d22b9c04081d7038613ac28284fb11ca237447480c300ee29d40d783e7061221bc032889919e6113c68e88510d8a337c64688e70902227402e8d091a161ff40348af90212014c5a580a281a3036416781fa8187238433b805080a72b9c0d788dd10a21b141ec85fb063e188c2e8805301860f72020c1650ffe1b14020836b0d7a0dc40d183bb09390216068812e80d31eac291866b095e15ac340849c80bb0f8c6088b7517fa01241748ae70102075c0e184eb0a0a06bc1f3830910de019446e8d1d191a0d7c59a802e80a323842ef844f10a21b140ed80bb0552) (q (ReplayFast.packedGroup 6 0x239419b83f5001205c4124877d14ea03e41848899020a1d340bc88c711923234631800f0bbe19dc29781c311ba21242408c4d1822036c22785690236053405f83390342239c66f837905021e1c16180510c6e18ec17e82890b921e6c09586fd18d613bc30c82170d8a174c107886281db22d43e3835501e6042c07640958c7e077427a80950571016e08788e911ca016c1fa874d0e9e0e52087c8e500b60fd400888e90f8e1a6c0a84085989a1bf4309815480b71eac08788e111ba004444e88e90f8e2124240805b0cfa2324456808711221d343a7813f0bd205e4247875306e2018c0dd818d0a45016e087805b0e9a1d3c367848e80b7043c008885b00b622744748849090200240ed86cf010a054437b86e3092612a426085d509f2135c4528161061d05566088498821f12bc087415191d21f1c042816502f21292087c7ab02a2227424081550e9e1d3447486cf072a1b7c4388355021d055600481510e9e1d340bc88e910920b1422e84c082a723a400486810d8a1174271849c82a31eac0a8412b848213dc08e81f50256056a0a8c85b0012120444e80eb058a1bdc26040b781d602da0a7c1cb0f3622ec27b811d03ea056c09c814103260f7c2ff414d88a20c8a043c7c7119222b444940118022021c00e88e902a223842578311010623a4133811f02860d4c0734087803a23a40088311095e1eac00888e111ce23a43be8677089e0534041852f0902021c47288e91092120427a868300ea054c0bc881b029d021e44e808682a3238445a8836829f1a942d0414d91d2004447085588257050467985fe818b0314472407589ea110c26080750b6104561cf8963036d038e47487c711ca091447488490902002400e889d1166038c0f682d110c61ecc35f80eb0ee21de43ba82df0816109a008c135002102a6474865d0d3e1c5405486b0818b07b42c340a98d9215d2008c4af11ca239c47487c7079a21240958011090213d40a9401185a200240f688dd06f2091444e801d090223a4431807b00fa1ecc35f81750f1a19c40758011022a024c06280a9062e053c16287fd05b2109423f887b02a104ae00e80090256113c00e848111d200242f584790bae1eac36c86e30dee0c3412e412b825613cc2eb87ab029904ae47486cf02ca123c095415385a200240f6824511ba218c03d807d0f6607240ba8333087e031416e415185a200240f688dd06f20914431814f0c9a1ecc35f88cf012621cc0ac414f85a200240f68379048a218c32687b301260ae20a6c6f70981040e0818130811723a404581430cba0eaa052c003024e0d0200ccc110012298405280190995040e19782a481c3012402281d701c22d2c101801308ca0c7c081411f8cce0d72086c3e308d903ee1f180e88097043408f81f4800f05cc1c28c07000d003e02580fa801b00340078392828f01241f083a6828b345c0b341419a2e140209dcd17072d04e668a8500825f33a467e412999ce1332091cc0703e1047e68e862e823b34740cf410d9a3a12d2084c21b03c1040617a81e080cb019428640f9835e0f9a07bc65507cd03a63538c5881bf155414e402f81be00ba073c3190a9d039629a88e481bf011414940db843e136a068c3890e6a172a066c261003d014659a8a6115ce020459e805111b902ee06583ce81730cbc14740ab8bbe18dc0e340a5982208ac225409f83e61932048c07b11c9023603384e50d79021600486f50bad01be216858080db1d3c34d4045808a0e9a00cc0190e7101a647280090a6a01fc16a405f8f56002410a820d0ce20924431403391c22d2420186b6805b239400bc91d0f29002600b81830011005e004802d0066005c09e88e1116e0e6a00bc0170066017c12a86c50f7616b4474405f801200b409e803311c218e40a0404d8f4213f2019c009005a04f44708017027e0134436888111d2017c2ce803280bf23743338407108e1b1447083110106095422b80b88067017c6468d1d11d200b4631801707c630445ba8bfd14c201240048b350a4213ac282813d00e200cc184886f00ca23842018b49126e29d404684fb006a15bc46f8afb180a0b3c1ce860f090a08143cd823f026a337c5738ce700da12dc31384f7059a16ca02fc02d11d205940268009110221f443a813d11c204fc40f83110106139c098852d0d56027a026c009005a04f447088e90f8e0cda016c0090302005c004813f09022274016804d0e92076c36288510baa22bc45380a5089e1792026c89d09021eac004813f0d8a013446e8667057616ac21c827e809b005c1f18c1116ea2ff45308049005a01341748ae70102075c0e184eb0a0a002402f8b3507860c244378065167a04e464684fb1a3a214436288e518c61eac25780770c9a1a0453a8899000200bc60282cf073a121447484b100d21b3c22786c50cee0414094848f012101a65a581b5117204bc62c8c6b0715017e00b802d006a23a2026c02d0d9e005c2278009009a04e409f88e5027614fc06588510d8a227424087ab095e1934340800111d2239c1b782ed06c6007c34b81bf02d21b7c2478179049e11f424e404d809a2384091404d91ca00b40268009027204ec29f80cb113a12043d5813f026a1b3c474816500be19ac03e864d11ce0dbc20b8239003e040434b81bf01ee175c0b4809706f61af202fc017089e21443628009027e) (ReplayFast.packedGroup 6 0x94162400180122394003801711d2237c424844f00b200043ad874d02f201aa000c05900c6231c46488dd11ce1eac00488e5000e005c46f844f090223a43e388490d8a0204004837911ca23a4000835b0d4a114c03d864d0192024c15c82c509ae149406a408182f201ae367848f02a50166035889d0012001c4728233002e237c24088e90f8e17ac3a7888d08d61eac02c406f8b8a050a02cc00900b20f5c22788e910921b14143828505321b8c3b7406b800e2394119805711c204f41e680910f12239a031c8df11d21f1c031800711ca08cc02b88e1027a0f34048878911cd018e03680630e9a0e52031c06d113a00244728007002e237c227848111ba23a4424836904da021c47386c1065e078c1bc87530ac600041ad86a508a60a9408b875f0f6e0c9c02d84bf0986193421f82c50126096407a405780fa2392013c2f104960492011c8e90f8e11242f485eb065e1d2445986a9108e00fc3dd813301ce01ac0a1839a800f001c25788e911661d2444e839b020d00460b784af0cd613a43ef40078046001c008800911d2099c33384810f8e22740558337013600540b8874d04921af41b8806f018900564728009048a007406284af0f6602da008c8e90046001c133889d002a008c47487c7066e231c4648007108e099c00e808300ce0cbc3c780e70d4a0044358401582e2019c35e40118bbe02ac44e86670902101c3f180d10fbd001e011840318c63234530804900222bec0a381d711be12046268b7511d2002446e8ae70c1e02fc1fb80f70612009c5a4857b0ba2015c3e3889d066e05c404d82490efa29d402084fb0622048c031822d018a149c25787b311ce00542e480070f3613bc2c68c8d11be23743078a6115f6051c02481d715ce0fdc07b81c316ea0c2410f857b0ba208240208123001208b429381010a2a337c095406380ae23a401380230f8e0cdc04d877d09f600440208a7511be23743078a6115f6051c02481d715ce0fdc07b81c316ea0c2410f8403169215ec2e8820918c632346268c11051201d40808c6b03961e6c11f806119be04aa003cb7514c22bec46f88dd0c1e2b9c59a8006802b00241bc8095002a066a030c8dd0c1e2b9c5ba8a61166a000a02bc8e500ae0fb40048027048a03143d984af090223a444e801d062210ac07582c50dee072202bcc63189a004446f88dd0c1e298457d81470092075c57383f701ee070c5ba8309043e008c2018027169215ec2e882090512040464688e500121df4020807518d6072c3cd823f182213ec53a83ed017e1204474831111ce0de466f8b35053a000c24f824109ee015c250819b064a1eac21b871f0aa5015e0948141009633cc251404d91d23094613848b09121ccc339873700ae013401c40278022237c46e80bf0046239424088e9001206543e3802700fa030c372866b031e018444e8337116a177c0b8809b1192231c30582490c6a18ec06284af0f660ccc26187df09f221041aa831d0845009e00888df11ba183c5308afb028e01240eb8ae707ee03dc0e18b750612087c0118403166a11a42e8820911d21f1c6318c8d189a0a2408080270022237c46e802311ca23a442387c709021df41f6816f0cd612bc44e801d066e22d42ef88c9118e182c05986350c42185c30e80b7033a1e9c18e85dc804f227419b88b50bbe05c404d8063008201d463581cb0f3608fc47488470f8e323424084af016a009c01b406185a2237c0ca80bf048a0f3404c807b0232044c0ae80a1048d00de66f812a804f1bf463c83250eaa1a02011c8e911ca1f1c48e81350f562dd4530801115f6051c02482b10612237c46e860f15ce0fdc05788e5001223840318041024613ec53a8061113a023c1048b35017e2d2c6318c8d09023134011824919be00dc11682d10a4e12bc08083f30f0e076c2c4802718d613bc003851d02d618041118110804f33cc46e800911ce0de466f80bf18c623a40e5814f0f362114464833107f60634013403799be051c024808f05620c241fb80af04122d2c6318c11051201d40808c6b0f0e072c001879b0255000e63186fd07aa31dc63c81d9093e1e7c001402396ea29840088afb028e0124158830911be23743078ae707ee02bc00488e100c6010409184fb14ea22740478209166a02fc0ca8b4b18c632342408c4d11d219c40758023013a239c66f8081045a00dc29381dd19e604042e487870f3604ac45d86fd0a6e31ac08e84ef03ea001c0ad8b5f16c205fc18d81388103051c024808f05620c241fb80af04122d2c6318c11051201d40808c6b0f0e072c3cd812b0dfa0f540ec849f0007000c06f406380ee2392030c7ab003a004446f88dd11c205bc3358481095e0ccc385827911ca01f403d88e911ce0fe444e812d119e000442387ff11060184031882280df1ecc037404f810a013c0aa407598220cf2008c1350021016e24088e900b6040c26f84d50985016e25485eb06e901463d787ad0f4e23a444e826f00ce1af40b888e1010e113c2a88849095217ac08f83810baa068c02c83d7114a050c15a865d01521a7c2318715048613842d887a302bd0046008889d11d21f1c42484810012016c29781710cee0cdc08288b50bbe003c3a6824911ca0fd40bc8051018a12bc3d9807501da050c05a405196ea2b9c53080490102075c27d88e9002222743e3805b0d0a)))) (q (q (ReplayFast.packedGroup 6 0x2cd4276841f16ea015400a8004802f002401688e505a200041f880cb03ee0dcc1b1805f003d005600088e507e2032c00481f7012201f44738013838a105c0c2400591ce000447286ef0009000e59a8002800b323453088df14ea2be427d8b4b000a313403a80e10246001c6318c6b04521e6c60885f700922cd403880450786148410f8209021208fc00088e50016107c1f880cb16ea00241b980150026006424f8cf30f2614dc00b801b825e05140fa815b0276337c2514017894231dc63c860303b21e943cf80a4802b000447283f1001207dc1b1801f001623a43e3806d00be0594362864f09a2213a008c435002d000e37e841b0005002e008801511ca0024000886707d2002c3d68001110219c40fe800107d200240fb864d01ba0c040c288e680230004472801105fe0c043264011802223a40b280151102007400a88830036004447286670002035c1f4800903ee10744738557030a06f4326401d91c2020c27280670261006e00888e50efa00944734011802a009c0bb800111ca004417f83010c99004643e800911ba2394000877d10ea23a40fb80c1108e207407f88c9118e22040b28245003a11dc1c78011057a039425785750596006c470831100d2020c1c182c512da117c058401180022374472800908ee0e3c00e886d1102220c43a887d0efa23a41b981f70182211c12283e9090202d42f382c50f660adc2ba807f059600a4082829f002213a443f402991ba23841e6816f032a04f41d6866b0062058c07e8028804f0054466801510da2204441800111d20594472824507d2207c40e8149079a04f4257807b00fa0cb41d6800111ca002446e83730196237c12283e90efa23a442a807b00fa0cb4321844f03ee033424085e70f5a0adc2ba80a90b9e02240cc86e50cd602cc01d82c500f2022a00ac01502690076004800103ee0d9c1bf401591ba000400a80d7001223940fb83e911d2231447382eb030a06f419b857311c1006e1f4813d09ba0ec4195401580121df4472800107d223a446f88e71092006c3338551022a00944338481113a005200dc00111ce0bac004836d11ca09140fb83e911ba032c05d801b0016009c09b838d00fa19341da81a70126084c1d7880f01e1006e00088e7001223941f4877d048a007415e83210036238200ec8e70012000447283e903ee237406582eb030a1a5c00e85d6804b23a4004800103ee237c42482eb07d2154408a8667048a09f422788e1027a0f3419083ad02ca09bc451837109020d7400e80b70f5a15d4054808b058a182c233842d0ffd006e00088e90ad2208446f800911ca07dc15b8575054a08ba00bc4f5098d004e626804e8017239412280c4800305dc0004007982217dc0864001800e0024016800b000223a435487bb0042211c45f87c7058e02b2006c6a9108e00fc45f83190159002e4728077026a23a4000800b116a177c3e3800911ca001c00b86c5108e22740b8875900721eac24080b501fe15c40a1400b800e0bec631800911ca005c1f18a61009229d427d804503ae070c57380f916ea0c2406d8c110002100c46e83ed00ae239c0058b49002617442bc806519e61b144748847191a1f1c0ed85df116a00d40218afb0082183c05f85f7021a028c3cd823f166a037c07d8c6b0dfa1e4c29b8cdf0bfe05043d58165066e012c4648d11032608ec029878509b2117c1b8400b91ca0fb404880248003001c004802d0002002c474803f00b5000600d88e507da23a4003823d11c204f447387c7001622cc00482bd00ae00040ca80bf01de13740b783f90cd612bc03d812d013e12543c4800d10c603641e083c70f8200ac02c81df0442134a015c847005616ea00dc8dd0269002e09a88e5123a00f40058afb099229840248147056200244728007002e2dd418480db07c6318c17d8c1115ce0fdc00088dd0c1e02bc2bc8065166a1b144748847191a2d2c00d8a75008213ec2fb810d01461e6c11f80370dfa31ac074829d0f5612c42578680807b239400388e107da015c03d802511cd002e474800911ca001c00b8847046623843e380010d8a033c46e80bf00160fd420985770ed2239c2b1859f0dd61c6432786a5080a039436a854b03f207cc107814b0f2203d2005c00111d200244728007002e211c47087c70d8a033c46e80bf046612bc227800b000e2384472805700f60094473400b83b6002c46488e7007a018c312820f013e148c049866b0566150407a80d9067604842408405069a159416b82db0939002e0ed86cf0d8a23a442380090aee0fec256800b0dd61be423a85eb0ed613143df82ac80c7076c00488e5000e005c22786c511d2211c11982bd01ca15d432786330e421bac3768725105213042cd84d7061e1092000c8df0002154447487c70a91009609e878d068d00062578000801723a442480090d8a1b542bb86a50591000647288e911be000401283ed07ea002a012c001000e00243ca802480b722cc3e380d308210166003800911ca02441bc81c511d204f411e83b70f2e0e9416386cf0626093404b855d0bd2093a012c8df04e623a2000c00911ca001c00b88e90f8e237c00083ed07ea01b4012874d0d8a1d4a012c8e911be1f1c036889d000e0da41368087065e078c3a9856306b61a94229875f11d21a9444e848111be212422782a5022e1edc193805b0986) (q (ReplayFast.packedGroup 4 0xcc030849f0f2614dc00d84a118f20c943aa87570965001e00188e511c2005c473400391ca23a400080050006207c2b44003801200040fb80cb000a026c473801900060b4402f818505de0bb43264003800a026c00080cb11ce006446488c7103e20744668c8d11be113c47488550006002c002809b0002032c00c881f11be113c474885509ca02341cf801c80072b9c5ba84fb14ea2cd44708a6115f2099446f802f1696073c02a8c4d00ea01142d1804900e20f0c0f38c110af2001c6318c6b04521e6c2fb8521043e0824084823f19be000c12084f70f56002400081f7019623a4257807d00f60054340884b093e12c400f829d03820174093401d80ce199c004800103ee227424088e9095e01f403d80b7082e014402381848033002400081f7012201f40094015801200040fb88df0196002c03e807b109633cc00f8793003606f4250801506720f12002c00500ee2392002c00511d22394462833711c2239c00bc00107e2030400481f700fa01ec4258417003e06f42f680bd0259004e00080130011005603e807b0bda031a002c00b000a237c47487c700da09bc333844f10aa22742408551011a02e41b2808706d215f42dc87a704f1001647487c7066e001400b800111ca01f403d841711cd001653088df14ea13ec5738af91696) (ReplayFast.packedGroup 3 0x1600288df00061d2444e88e91166175416385e90a25001646f8003095e038a001c00311ba04d2001c00300ee2392001c0010012001404d8003000e089447288e705de0bb432640078002001447280cb0136001c00c88e6800f29840248b350a4201c453a84fb008a0f0c001817716ea0c2406d8c11001200040058005191a23244638807103e207447488470f8e183c065809b113a12041b98c63189a001c45a85df020a05c4046874d15ce22640d681e50512040400a85df108e113c33b800f0a5e046c0a682c30c6e0d0c0378784802b2bec020807518d608a43cd851511ce33cc05a8015002e239200acb49009a))) (q (ReplayFast.packedGroup 2 0x8a003c005000e000406b800907d605ec4734007800e1d24001400791d2000c35488e5001200040fb83eb000a035c240884711ce0bac0c28697000e2384005801711c9002e25788dd0cce00440058251113a237428d86670006000405386051032200c200400b913a1d9a003c0030f7623a401080830019) (q (ReplayFast.packedGroup 1 0x237400080cb0012000c47281f7012201f400988e68007000c03b88e480070014003800100060e4400481ef01ae23941f8807d00f6212c47340038006) (ReplayFast.packedGroup 0 0x100e62392000c00100060fc447240038936))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808100420a00000200000a000000000000040008000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808100420a00000200000a000000000000040008000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808100420a00000200000a000000000000040008000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 87, 102, 157, 159, 181, 205, 207, 213, 218, 228, 235, 243] 0x808100420a00000200000a000000000000040008000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
