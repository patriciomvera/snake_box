import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c4784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14e29451883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846e8d1)) (.fork (leaf 0x15e27c4780f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb6565234)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd5da4346)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22c454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc6d8623e)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b634c6585b)) (.fork (leaf 0x18624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x146685508))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe2dbe24e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61b43582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x20238460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbf57723a)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b875) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdcdb2362)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xce595242)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe7dc8250)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21e434867) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba56d236)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc2a835) (leaf 0x133836))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde19c27847)) (.fork (leaf 0x17e2c45782f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd9dac248)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1762b4558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xca58d240)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c23746d89d)) (.fork (leaf 0x11e23445883) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822c4568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1288a0)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x5702e)) (.fork (leaf 0x15229c52889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc357f23c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2744681d) (leaf 0x144681286))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdfdb836e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x10b13f) (leaf 0xea1541a815)) (.fork (leaf 0x1da2c45682d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b627c4e89b) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e2444788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb255d2b8)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844f891) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xeb5cf252)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c629c51883) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d6394718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb8569236)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc5388f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd7da8248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc568ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc8589310)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1822c457831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e26c4781f) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe3dc037e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x102139) (leaf 0x87)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394628a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646b859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1348b8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdedb624c)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1d632c5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122894)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63cc758e3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4e821) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe95cb252)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c4784f)) (.fork (leaf 0x10a169) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d2394718a5)) (.fork (leaf 0x16228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbd5732e4)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023c4778b1)) (.fork (leaf 0x17a2744d81d) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdbdb035e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15222414809)) (.fork (leaf 0x1d62b45588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1722644b889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23746a89d)) (.fork (leaf 0x19623c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1822c456831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1458da))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe6dc6250)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x6a054)) (.fork (leaf 0x1622a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc4d82302)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63746d85b)) (.fork (leaf 0x12622c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578ad) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145683504))) (.fork (.fork (leaf 0x10615f) (leaf 0xe0dba372)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61cc31853) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd45a1246)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15e27c4788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb4561234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1422744c821) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xed5d3254)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be33c6588f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1c629451883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11b806)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x124818)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2402803004003004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc758730c)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622bc54831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2844f81f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe35bf24e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x85)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc05792f0)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c64859)) (.fork (leaf 0x102a03) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc5782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12681c)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c437831) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcf597242)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3ac728e3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x129822)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbc5712e0)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2684b)) (.fork (leaf 0x1622bc4782f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a26c4681d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0xde19c2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12222408809)) (.fork (leaf 0x1762b45588b) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13225c4a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19623445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1622b454831) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe65c5250)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x6604c)) (.fork (leaf 0x1722a453889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744c895) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc3d802fe)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe05b9370)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc39853) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1422741081d)) (.fork (leaf 0x17a2b44682d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62744d893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x123816)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb355f2bc)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c48821) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12a8a4)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f47d8dd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd8daa248)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11620c05803)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x120890)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622bc48831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe45c1380)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234467851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x4f01e)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3b85f) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2744a81d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdf5b736c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10413f) (leaf 0xba1540e815)) (.fork (leaf 0x15a2ac5282d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xd159b244)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb155b2b4)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844f899) (leaf 0x14685c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xea5cd252)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3182b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d80a)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x107145) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc5388f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422744a88d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa34c62895)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1422644a889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1622b448831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe75c7250)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x73066)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa2744a815) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11f88e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x10915f) (leaf 0x12789e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd55a3246)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb5563234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227448821) (leaf 0x14785e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e32c6388f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63cc758db)) (.fork (leaf 0x16629451883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e27c4780f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb6d66234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd65a5348)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc758723e)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f636c6985b)) (.fork (leaf 0x18628c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4d897) (leaf 0x144858))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe2dbe37a)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc35863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbfd782ee)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1422744681d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c437851) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xda1341680d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xced96242)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63cc6d8d3)) (leaf 0x1171b1))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4e891) (leaf 0x14c691520))) (.fork (.fork (leaf 0x10a163) (leaf 0xe7dc838e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(bitC h 23 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e63ac71863)) (.fork (leaf 0x1a224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbbd702de)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12581a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x18620c21803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcad8e240)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe5dc4250)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x5b036)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa25449815) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc2f83f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe05b924c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2b45282d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762744d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb2d5e2ba)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1c22844f891) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12a824)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21c434867) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x110a1f)) (.fork (leaf 0x1c62cc51883) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6394718c3)) (.fork (leaf 0x11018f) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb8d6a236)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d439855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2c4578a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x1422744d81d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd85a9248)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1181e9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x120810)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e22c457891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x148689510))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe45c124e)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x105139) (leaf 0x4e01c)) (.fork (leaf 0x16e2bc53827) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e80c)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13a2544681d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdf5b724c)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1d439853) (leaf 0x131832))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2c4568ab) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10f18d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x14d693524))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe9dcc252)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbdd742e6)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdc5b124a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ba354698c5)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x1762bc558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b22644b889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1e22c456891) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe6dc638a)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x72064)) (.fork (leaf 0x1722a452889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11f80e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc56891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10815f) (leaf 0x12781e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd4da2246)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e27c4788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb4d62234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822844e891) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 14 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15629c51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d6394718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb7d68236)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc558a7) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x141852))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x124898)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc7d8830e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f636c6585b)) (.fork (leaf 0x15224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822c457891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe35bf37c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1a62cc49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646b899)) (.fork (leaf 0x104a07) (leaf 0x134838))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12689c)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235462895)) (.fork (leaf 0x1021c428831) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x122814)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728e3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1298a2)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c4784f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d2394718c5)) (.fork (leaf 0x16224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbcd722e2)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d42a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2c45782f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1422644b889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1822c456891) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe65c5388)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x6704e)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc4581300)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x20220430841) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e634c59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0x10115f) (leaf 0xe0dba24c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc39833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f45682d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x123896)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c6785f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11a804)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1c22844f821) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xecdd2254)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023f4768bd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb9d6c236)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba15426845)) (.fork (leaf 0x1de2fc588af) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2744d895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd95ab248)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b45582b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc9d8c240)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1922a444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c457831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4781f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x128820)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5602c)) (.fork (leaf 0x1101a7) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3785f) (leaf 0x110619430))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2744681d) (leaf 0x143856))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xdfdb824c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x10613f) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x102159) (leaf 0xd1d9c244)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be36c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x138840))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb1d5c2b6)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4c821) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xeadce252)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61b43584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d88a)) (leaf 0x1ee2fc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b899)) (.fork (leaf 0x106a0b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x109145) (leaf 0x20238440861)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744a81d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10c16f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1e22c456831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe75c738c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x1722c454889) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc658523e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14624c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc56831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe25bd24e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x620bc1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd5da4246)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846e8d9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb5d64234)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c22844e821) (leaf 0x1478de))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28c42278284858b1ae435e8a4a85773ab40c38eae856b0ad451642b98e0a1c0c0b942b793fa2862150c6bd0d6e0a841458176856b174c55d85d485671c0437e817285570aac51542b18cae25ca157c78703ba08da156c6a915861aaa155c5b7157616d2083c10702ed0a9e517867b158619e2150c9df13ca292a14ec13f02ed0a6e51b829915220c4214cc315146d0a5e37d8a3e852b188451d42918aa628ca147c2c1057605c2145c885026a222a144ca2b049201e405d42878492077411d4285836228c2141c77d0f06292a140c5bb145509fe46f88eb149509f64f68a3284eb225413a427b87260df413cc343068a05c213bc13910e209d644c817684e716fc515427194622534356426f893a1cb212bc0e501ce05d212ac837107605ca129c393145504e6436813910e1093e19d833702e1093618d832102e9091e7678ede837706ec68442458376341a11fc1bb1a0908ce0dd8d02845f06ec680418d831a3072115c18d183508a60c68c18844f063460b420b831a30520cdc19b181d08260cd8c0c840f066c60541fd833630220fdc19b180d06760ce8bf083ef06745f741f5833a2fb20f9c19d17d507c60ce8be883df002c5f041b5836a2e3a0f6c1b5171907ae0da8b8a83d306d45c44197832e2dba0cfc19f16bd075e0cf8b5c8347068c5a8419383462d3a0c7cb41031e064c59941d5831e2cba0e9ca230531047e511811e83a31f0c51d41cf93aa14ec38641cd871a0df20e3ca2b007e02da0e1c6b70c321a020e0c5f10be6292a0dfc06502e106f60708a2c837733f40008cfe837306b451841b7945e1a04555867e83532d9c5b4853c833b2f940be8be68337300c602812b825618ac519412b946204ac51e4195983e30840c8c161145e193c518418d98220604609418b97a22f3c5d28a75174d002e5c9800b035606d45e5818b16fe2e3c5cf800b036a065c5e5818b179a2ecc5da8ba5174e2e6c5c681b716f9062e5de8bbb16ea29cc5bb400b837206ec0da8b9103562e0c0d48b73033e2d940ce818d032206540cd818b00163b7476d8af48017002c581418b83162c420cdc19b163506560ca8b288323064459c418d831a2d220cec19d16ad06ee5c98ba2837306d40d58197176e2ee45d28ba717262e7c5c78b81036f2dbc5b38a6f16d1063e0c78b1d02f22c7a0c7c18f164106d65c2817f170d06ae0cb81a916e1065e0d581b5032e064c0c78b43168a2cf45988b33165a2c840598b1e836b068c5a941ab833e2d820d4c1a9034606745aa41a9833e2d8a0d1cb4b00062d320cfcb5902f62d6a0cec18d032e2d1a0c6c191031a2cda0c8c19503222c9a0cac19b032a2c620cdc19b033a3b6c76c8af2833b002c580419b83162c3a0cbc18d03262cd20c6c191031a2c920c8c19503222c5a0cac195032e3b6476b8af0832f002c57f419583162c320c9c18d031e2c8a0c6c191031a2c520c8c19103263b5c76a8aee8327002c57e419183162c2a0c7c18d1626063c0c88ed31da22baa0c8c00b15f1063e0c58b06831b06340c78ed51da62bb20c7c00b15f50636584818b944e2c12005ca2315ed00260048aa9001506260048aa70015061e0048aa5001506160048aa30015060e0048a9f0015001e0048a8d001500160028a5b000d06060028a59000d05fe0028a57000d000e0028a55000d00060008a53000505f60008a51000505ee0008a4f000505e60008a4d000505de5148a25148d05d65138a23148905ce5128a29148505c65118a271481055e0058a21001105560058a1f0011054e0058a1d001105460058a1b0011053e50b800a829b2854005414b93e2002a0a4c9ef0015051e4ce800a828b266c00541439332002a0a0c997001504fe3ef8006827b1f6c003413b8fb2001a09cc7d7000d04de3ea8006826b1f4c00341338fa2001a098c7cf000d04be3d98002825b1ec4001411d8f5e000a08dc7ab001504663218006822b190400341118c7a001a087c639000d043631b8006821718d400341098c02000a083c565000d03e62ae800681c7156c00340dd8aae001a06dc555000d035e28c800681ab145c00340d38a2a001a068c511000d033e2878006819b143400340cb89b2000a064c4d50005031626980028167134400140af800e133c00240ad800e133400240ab800e132c00240a7800e132400240a5800e131c00240a3800e131400240a18006130c000409f80061304000409d800612fc000409b800612f40004099800612ec0004097800612e4000409589660022049c3c9001102461598004811f0abc002408d855a0012045c2ab00090226145800081070a1c0004081850a000203ec283000101ee13c800880ef09dc004407584ea0022038c13f000901be09d800480db04dc002406b82660012034c1310009019e097800480cb043c0004063821a0002030c10b0001017e084800080bb029c002405781460012029c0a10009013e04f8004808b027400240418136001201ec099000900ee04b8004806f01bc000403580d20012018c05f000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x34c20fec2cb1a7d07ce0f981fd073e34820fec3af1a5d07ce1658d3c837706ec0f983c319d907ce1da8cfa83d309140f483c319d507a61da8cf883af08fc0eb83c319d1075e1da8cf683ab08cc0ea83c319cd07561da8cf4836306c411481a317f6081a0d8c195184d06a60d4822703fa07cc5fc41a9832a30920c9c1e9036206a40eb819303aa0eda243c4e7007e28aa242cdef072a37b21d9c8fb145a0ecc51b448382f614cc294407382f601e4039439d945e1aec1ce4383945e25fc3108680856f05e41c140f982fa03e2089c17d02b204a4089400980120ada16dc17b05b5070e0e18a2e84d7099c1354273945616e45598272890308dc541823a88ff14e40bf874f116215a223dc485147d036e06d8a2c815305fc05444778d5a28c2238c6b3146111a62428a3e88cf11fc51f43fb87f628f2232c72f1465118e3958a3288c31cb4519445f8e5228ca22ec0070f59116e3588a3088b31a0c517445380021eea226c185133d111e4978a3a830f061c4fa4445800a1f820c4c189095102ee05d8a2a888716d451544418b7228aa21fc17f0ad10a36000828c887b000c28f443b82fa044a21bc1810c8902de05b8a2a817302e451540bd817a28aa21ac179005906ce0d98a30880b101451e4403880628f2200c401147906be0d78a30886305f4306430f861e28da17ec2fd14690bee17d8a3485ef0bdc51a442b926228ea214c9331475109e33f8a2e884b19e451744238d0228ba20fc67b145d107649a8a3a883706245094317862e28da186c30d146d10364de8a3e8817270451f4407801228621ffc9b9147d0ff64958a3a87f3270c51f43f7937e28fa1fac9bb147d037e06f8a2c87e7120451f43f18bb228b21f7c17b0a510fb62ee8a2c87d7174c51643e98baa28b21f3c5d7145907d600484b483d7101c2068a48807f00fc51a41a383ea07ac5ec8bdb17a22f3c0c583e703d62f640c58bcf17a22f6c2f48bbd17822eac5c981a287cf28ac0768bbb17822eac5c981a283d707ac1f383e903d62e4c0d18bad172a07a40d881a903ae064c1db81d51656298459643e983d62e9c5d58b9303450f9e5d28bab1726068a193cdc3064e37121f2c6dd04e90f8e62a86bf18ad0f8645688b114950ede1db8b3e86bf0d7c75143df86be3a820f5c1eb178d06a60d48b6a836306c45bc43dd9cfa39fc22b8a3c87a711442218a48879f0e4c51a43cd9ae20c8c6b943cb994e1cf465443c99b86226c6e243c791da28b21e2ca310f3213cc35943c399c6099c67042538e4e28ca0e3c253038d0f0613c8488877b0e0454a837a808f28dc15e83a9008d0eee44b8893149502fe51580bf14be02ea1dcc6530cb205ca133c26714661e8451641e783ce07940b843ab87520eac51683138aa2174a177c2ef147d0a5628081ef862628da0d5c3ff147906760bc84dc8337198c32e8172832f0a54517418d908620fc0b9400b87720eec0c6819b033e30040ce800b1726065c5cd81ef03162eba005c1ef031606ac5d98bc900162f8a1ddc19518550ee661e8c2c83ef0654614419f83ee0ee40f58bc9033e06ac5da43b997be07ac5e28bbb177a2f745e88a77179d07ae0cf8bb11726068e0c78b96833f063c0cb8b9c831f07ac1dc83bb033e068c1db818e877706a45b643b983622dea1dbca3707720edc5168b3d0a022cea1dcca31167a016c59d43b79676016459e43b599de001c67843af9a52001469542cb946a34dc1658d38875b0eb45168dfd075e37fa1d6cdfd11f637fa1d2ca2f147639cc4c38e7486bf28ec74f835f1d3907b675f81891d8106d676380091d9106ae0cb8ba1036a06c40d58b7e832f07b41d281a9032d0e960d88b7c83532d9c0d48a2b010e2da21cfca371a3a346c1548a3c844b329c1128ca883632dd41488b76835b2f3c5e885fd0bf205da033ca31035a019c0d8439d89ca1a0a098ca3b026e04c4495439b8a6a1c321cbc90512fe25c21c1c56d09c613721bac56b0ada05ca1b9c5370ada21bc08e817286e339442058e52866b28ec4988ad312650cbe19a832f02e90dbe4b68ac712e90db61af8a3a86d7120c51f4369945a16141b3c7990ba5011e51b824d02ea011c14d4365920e24240b943638cfa28ba1b0c39314690d7e4e98493147d01c651685d700e20d762f1817686b70ea41bf4359885e10cc52443578b7a28aa1aac0bb0eea28ba1a9c3df07ba05c21a7ca3706260c5c53388fb145903764388ad310e501c651685d701ba174a034ca3d00d201c4200434d925a28ea071c88f01c622121a4c1770a5609d44394341841e29ac109433f8d5228c202cc059146d0cee36d86d714950cce36c86df14950cc65188a3705f2113c168830d035a02340338174865b28dc1d4829a86571d1439f8a4a86531ac455686ae864f22ac4528176805f00bc51a4311862228da192cc5b18e10c564478ab711110c2e4478ab911190c262f286d10f5903e630a860c81b7036c07c85d8860f3a1c0c28e8881c7038c14e42af8eea0aba182c37f15360dea180cd951b55060e70581831c190bd675482f481c328b413080e085ff1cc451942f9946e113c18842bb85763aca17ac2bb1d610bce2b885b885df121c545847e85c30b842ec423984722a2411a42e1955a176a16fca2f0eea195c16eca2f0cfa043c33d42db8ad614a216cc61b02ed0b5e248848285a3)) (q (ReplayFast.packedGroup 6 0x397c71e8e448be71f040bb45f19ca216d472945eb83260f740fd832504160f8c62145dd863a0c7c52445db849a0a8c18b44ed810a021c43640bd945602e453580bc89c313b4270819c8bb3357451b8d7f1b020f346b28d451a9d175e6bd8d7d079a351424a45bf857612cc17a85be8bab117c56582528ba71bdc37f85d1849212022e7c4151479173651d89cf0b7b1efc1a6400b87ba30b42de800a8b9738641ed8e1a87bb2fcc0cb8bf483db0f7451b4193945e064c24381ec890b121451a45c191ba28aa2dfcebd036916f60d1819e8b7715fc2a583ee8b7300f401d80ba8b6f1124216413d88920fea099c133027a22322dac947128a05da2d9c1730336160e2c184f9033916be5e880ed179d169e2bf858302e5169650189051389165e51781730772184c06a40d181a2035c1f440c5818a02cc1f5459587e2033c1f5413f826e04fa2c5ca3f13d210322bcc5e50bce292a2b4cab310e9010e51685e10a8a0fc2017c02f008610d22b3c44b08590b6e2a582da8acb057c2b1c26104710a36152828c856b28b42a882b4855b0ab451845618bda17ac525455f94621adc31384708abb1adc0bb455b93d2154444241c998aa072462b41a9994e1d1c654418f87c6310c165418b831e062c0d445599af6155e6a78d648aab315436a8c568aa718640e7c781039d150e72889471ca500c605d8031016d146628c8362835728f40d58a910805150644c8547111514fe7188e448a7b1d2c0bb453591f22394525453398fa3212295c3b90a550b56653874b1951042e230810b04a5076e16a82cf02e107660ec81db02e114ae3078430881b0fdc574840c8a532f445e780f701fa05d2293c43102e51496516826101bd148e6dd8dd08a43342c0e88d0c8a3f034c06683e88a3b09d4445451b871e0df206ac41f01aa108a28cc97b1302292a28bce491cb9145626f84af057612cc0d882f50411144e39c81768a230e0454b837c8a1f321464d450d8a620fba09fc13f1119041e516855111160a2c08383f082230d34088841c88cb0464086846487cf0fb455b83e68a1728b42f0854707e1142624883f28a0f193451745038eea140a282c7710a0719243b541498292292a27fc10101fe292227ec6550ca205ca1edc913147e0f6c51e44fb825210ea27bca2b0a6e1784140413b885204ec1a644f58ee213c632b876a89d714f451544e98cae25fc4bb44ad858e12b2273c3d907ae05c2256c03302c610d2255c57d07dd12a6485890d02e5129e1918a34848b395412244a59c5a391a251ce2d1c8108a670f8df3045112866e48ddc893f367c6dc449d9b3e36ca24bcd771b1912566a58d60876b352c6b3439f876a0e7a249ccad1981122e6568cc6878709b464b43bf9902325a1d7cc811939082e1058c70874b30cc6264195832a311a165cc33188d08be11784ad1bbd08be11784ab1b9508be0f984a91b6907ce0f984a31b4107ce0ea84a11b1d07560ea83c31af107560ea83af1ac5075616581d503e608bc68942cb859635320eac35f03aa127c66c435f8612127466143098542125c65742a184da125464c426d84da124c641429f8d721aec150426d8416122c639420b83f6082c62e41fb832a07ec624419583e2065461a402d801e00340bc804d051e00b2003c77f000e0c22123c3bf053d04161df81048457129c1364121894a04820c7c18f045506a60c78bc103520e945eb41f1831e07c41238bc2860f0c1c1af44b189620d7a25ac3070969137e25884b489bb393c73144db9c9a398a26cce4f1cc1135e7268e6089ab389c71d44d39c4e38e2268cde9047d133e6df8dd6899b37046ea44cb9b7e3752264cd951b59131e6b68d82898b35b46c244c39ade3612260c2271aad06ee66681ba897f333c0dd44bd994632e225dcca5197512e663c8c8c8017002c634422b978207c20c7c22b031e2e62115cb95175906d675b81b484133ad40da41f79d6e3aea0d8ceb51d75067e0cf8c508017067c0058c52834706c461b419f897207dc11582090346067c5ff44b9836230ea25bc1b1187106d675c81b485773aac15d435f9d360d7a25ace9906bd0f7e74b83de89673a541ef43079ce20c1a258ce6f060d0ede73683b6895f39ac1db42459cd209121d6ce67048908fe6fd823e846737e411941839bee060c1d68e048307060c70944ad9b8e12ae6d884a99b3a128e6c584a19aea0f0e6af83af85963522113cd19044d081e68b820683fb34540fe439f9a2207ca165c22f05960ebc687839f1a3d0ebe1d78d2c85970b2c69d41bb99be06ea0f4ccdd03d1075e66d81d6876b335c0ea422f893e08bc1da8cd5078633921dac3b519e5127e65f849d9956125e64a849598fe124e637848b98b2082e62281fb832a30c20f8cbd5035106561d28195041607ec5fb8bd303e106560ca8c22874b2efc123cb951751064e596819283db2cac0c941b5848e06d40f68ec4836b06d47664247848e0e940f68ec2874b06d47654307860e3a141d28e7a860f0c1c74743b7876e3a0c1d28e78876f0c1c7464245848a3a041d28e76848b0c1c745423f847e0eb4704423f8306385a119c233075a381a119c1831c2908a611483ad1c0508a60c18e10844f089c114839f1a4d08a61d78d34844f0b2c6a14207840e089c1cf8d24844f0ebc6994207859635020fec1fd040e0e7c6914207875e) (q (ReplayFast.packedGroup 6 0x28d238cc76d0eee292a13fc6b90d7a09fa38bc4e302e51c4e00281768d17157430f81b68c8719543214045808a1a2a202c07f018101ae03584048cd719ac13b46cd912a1b3209ec13d1479191e35b84268953026404e86470c2a18a4254470b8c9a28ba384ca37062e299c0f7470784ce08ea21bc6190e6e1adc21b4705946e115402a830c8e0728ac072868a8dff28ec4bf8a2e86af28ac1ab8aab09ed18c651f8905140618c2117ccd304b633420cfc22f033e149c625419f833e318a293cc5518ae310c5438c4088af115c51e44a98952149a2fac5ef0bea05da37aca2b049218e2379c5510b291b8e51787710b951b862be858102e51b7e51b805507520c3215cc9050572271236dc52f07dd1b664428adb110d1b5e0af8240872b0e5451a46d38f2a15bc1f844f1940a1e542b784f08c7f15bc3b54135945e1adc30d8422823b047431f89cf026a19ac436406f91da01661d9837e809f084c027806f04990106020805914591b46516878f0bca0fb2367c08504191b363e084d08d970e4452446c9849208da310c6210ced0d5e51585370bc20d5a363ce59076d18c6420823e8a43329c10f8ca889ab0db410644d38fde1fc4159423f939e08fa25dc4bb1922327a1eec7f112d9053e12481dd048105260a7814882970d340a5842a847f28fc1fa8acf07f108a611f822883fb08fc26941d783ae07f2117c19f18c908a631884d4844f18c471b4183830637246f14193845214840c983dd045d081e1038521044e3562362c2071aa918ce1038d528307060c31942339bce08ca2ffc9ed1465115e22b8a3684b728bc12d878714550cc64e785fe806b00d4198419b86ca066a350c0150d4119de04f86768b9b173451d468d90721a32004c9910011188e052862289f71bbc29884aa856f13e415b44119ca2394c1b8841087ab0f5427d46b586da26941b546b383be06443af823483a707440e943a5896e0e922eac5d514651ac637a86f30d5f1fc43f781728d5b28ec4e7813a87ef27a41fb46ab939e28fa354c57b0f261bec28146a79bca08ca352c05108691a8e12582431491066e0b9819b0c521b9c30b46a189ce0a3234ec69d147d1a7e48289cf07f11a7641c89d50d371bac2c54699907227a44454695945e138c2e546178c2e10c2206c40d147d1a4e4ed841a8d1b2754346468f84920842346c6eb0c8914061d48386890b0d941b7405b890a134a020c05b0a0228c201dc03b00820842345ca2b00fe02fa344c7f10fde19ea343cdcd0d0718cc6f081828d0324f4729467f98aa0ccc62b40e198aa072c62b405d85ca0be202bca2d00aa0382029c05300ba0842022c04500ae084233eca2b05022aac1ab455d8d7615721f2cc5518ae15541f2467b8df21bdc0b940ef822a05da00fc021003e2f445e7852901de28ac3008a2c8bf317e4257467993b2106a33bc3650f7e114a250c4a1045115d646a88cc8ac718bc2b1446388c22b04231452d8aea14b437481ea809f083402782128ceb28cc64883cb193632c22b4ca2b174e15a2004c7a3001119ce51d861b0699116e51886b70c4e116a338c98b13220eea325ca330b2a042c08342cd909221340b941eb909a153c1f740eb82ce003416680330c9503a607480eb03d6095a337ccb71922326a170c2e11459192e21a8170833b192c271819c8cdb06a416a81768823104452442b78c960ada154c2a9147902d63188e34816302d4058820c8cd714dc0bb465f947a112c1fd465b947a112c2014655882628f2329c5890b0e05ca27dc15b09f519460cb83fc8c9f1bec322c9e91389190629787bf02e5094e3ca825289d7015417c42d18c8228ea01aca37146201242278311006a0b42043c08709d5190e2da800302e919062238abf083918fe3df89cf10e918f602a8a2c8c771f2c1fd4123822e048c21d403d837a00f406f433d871e0cf42884639816e011405c435d8bc20d72036c20d00da084231bc0e901d62922092c117024a10ea2e5ca2f0c3e25fc20f405b80b628da154c2a9146d15a60c581f10b5e2eea28ac24f0a3513462b4886e83db07b428a44b183da12c2242c48509a108a62e58485045109160f68244875b07b41d64183890a060a25bc3dd096d0e7e290839e83fb14840fe430987ba064c1848cc6840f148410344c18a4213020d1c3dd0345067e1ee819e83e7064c29083dd03e636ca1e1c3dd03260f0a150c3dd03260a820eac19307ba14840ea8d8c832b064c1ee819486bf0f740c9835e8c6b064c1ee83091981082e1ee8193041507ee1ee819303f507c61ee819303e1062e1ee8193031509b61ee819304da327225cc00b0971137e0f684de860f07b418344b583da12d21dbc1ed076d12be0f684ae89ab172c26a44d38b96134a119c485046508fe2428deb047d18ce2e58e228c63172c71245778ae615dc0b9462f82b205740b8462d94560e4c018462b82ca059c0b84623945a029c27980708c2728bc1ce84e50d76184a310c845108e05ca22cca2f08b2184e55f83628c1f28ac1c98033016d183665382231951182e5158249017d1826154888e8c0f28d4190803905f50b26502848085870b0c164817087ff28fc37d89e907fd18162a488888c070924240460197a217a45e740f5832e187c10a40f381ea03cc1ac45ff895205cc3df893681c705dc3e280e28b9b12a42e681728bf3) (ReplayFast.packedGroup 6 0x6d2417c25d0dad20b62a583ea8c470294311482b9b9a08ca0d4c1a9035920a63628d68904f373c119482595720bfa411c5850e0628b2386c6e50a261c32104c36d139e0fca0d8c1b104111b0e5e885f5179d1b0636086c31495208629c8549087d0b5e2848aa105ad207e55083f2903b0af4280481b8f8a05da40cc18b0595205e6bf878685af0ce416b42118922021410847bb97a213fc5e7461189321eea218c9090dee18443128430902b38a425148139b7a37423cfc9eb0f3d1f1e63e8c91073d1e9e24c848d08f508661b684d0842f086410b85dc8cd7021c06e45738156028c33542258ae61e9a097c9cf13d204ba10dcca71952089410d473d849a0a6a322c73d1cb1190e72886431ca516964f485a489a7280c2698644851b0d0c146477d82ee09d421f411383ca004c08946218136028431044f18eea13c225fc1dd0d9112a605086fd095103ae008800f01d5081e25f8206837706ec10344c1897e130215dc1bb098107de15d81f683630aec0d843018efa0c023c4c77d1b511e1e3be8da6833f067c3c441e9999607a215ccc610f0d04be50282b8823b04bc08e45b38d5e16ca1aac25b06a90fe61fc8a3e8f6b1ed451546e78f8e28ba31eca37076623b431e83108da71b4c5164677813619da350c0110d4114c642185308c2f1b9c30b4447888e28ea08fc197023d1fe65e88bcf0ff214a233cc339071e1442129ca330aa2094a0dec2570379153e3ca85948a1b153c286463591b619e21cfc635073d204615e839308a5203e658848a8c4728b4053862286130ce40e641d78612075a406cda51b5e36da405cdaf1b751e3e2a3843e80e328b41ae878f00e1202619283ae900f0af41ad43f993ee27341fc480589e60fa23a5c8d50ae21d2a401c24d05f5200627f83f08fff1534170478d9afa1e323fec5870d5d03c65e880f1179d1f8e5e88bcf0fc614a23fdc7f10fde066a36dc6db02e51fe600285f48fef089c72447f59a8e28d451b8d5d079a125a3f9c2bd146d1fb66b287e483b3097c0ec82408fd733240f447e983ba08da2e7ce510b9e394a3f3cc5f0f0d16ee4b78ae512d508fe51f8905047d14c629885ba8fcb35ec3c647e3830217d23eeccb10fb91f8616583248fbf07840f181708b771ba42dd47dd9aca33140eb8d4e8fb71be416d47d992e22b244ba47d7864a321a1efc325077d0eb61d682f587be0bd23eacd511ac91f4e6db87d19af61e346d145d78bae1e323b0c21f000a19b233acc87192219d464d87608f9f273c4e247cd998a075a3e5c325190e326a2accba5145628b45dd86010785145e2ac878c86bf0d7c1cf41ed89ae02d428b81ec8f9339443b38e528f8f1adc30d8426874300cc0164259806610d20c4c2590742062227dc1730a9a13ea3e1c3cd1a891eee2468468892f125424b47b98dce1ba40b94075846a01d411b47b7808210d228cca2f058a14623dac4e50bc609ca278c6fb09e11ece517864d12fe04d23d8c3b311da0dea11ec25d048608f23d7c35d04e5181644c86048f4f1be43d347ad945e1aec27283628f570db423447a984ea22322accd5d146e28d46a383cd0ab1197646e88d506f9185e32e86290c2d1e9e2a786da8f4b09d429b80dc8ef715bc2bd877a8f47237446a837e8f43021c10a45d79aba28dc6a88d650bad1e7e47c840685b714bc16d47978d9a19aa3c8c7bf10d9087e653821f1951188e1ae862309e61e3e55b83ec8e971abc3a4c8ed11991d0e06780d708ed142651f83390a1105fe0bf81768bd7033c22144b389660bd20c9c74917261d0c0c944c98e862e4c2f541ed8e9607b224bc749092d0c265c9874306110c063a484c8845f1d2418041f38e922e4c3a1822f03e50f0e5c9874307850a865c98743054106565c9819486bf2e4c3a1835e8c6b2e4c3a1863484172e4c3a1820a83f72e4c0fd418b9726062a192c743064909b63a18b9304d912e63a184b880171d0c0058c79191d0aee3a582ba85eb1d2c17a478d8e9236423c4c74318ed1e1e3a18c748efb1d246c9477b945a0ea41bd477987520dea289c7370a251dbe504857b0ed507563a18749172635740ea45bf8e9612d42df47678b9e05fc2da4447832e111c57286508ec332cc63e83be8ebb25fc32b896c8437086c524448b8916075a3adc19707a91d3e4bf872c8e9b1e5437284f48e973a942ff8ea68e93361c41e8d888e8b328433744eb89d628da10fc223043e05d23a1cc6b03be31b239fc39306f91cf67228dcd0e491cd605a8e488927124c1cf4733890e28ba229c3a906fd0b360b982cd08a51cc61a3837a8ad328dc22782bf061907c65c981f10ad11bbe3198d688ddb1bb437781728433093410c85dc83e307c40c5860117791cbe043808510dd1cb64b98ad912e11906268864101b91cae517848708b1199e133875b0471044e27381128863199c218472982b6058c13c438b87460e2c1bf46cb87121b2a197cd71065e35ca393c1d719623312392c6831c61075e11781d6832708bc0c9439f845e0e7a0f4c22f03d112fe11784be837708bc0dd41d5845e0752391c04b0869191642586448bb335ac2ec4721945a015429246179212185a299ccb50cde0f2c29945cf8caa173c0ba471f88720cd236ecc550dba315a321c5cf0c8503be06a80ef084516362c7858d08b1062624781888e3b15740db44398872)))) (q (q (ReplayFast.packedGroup 6 0x28d451e84ad051a1f7c021815b082e035e0c48393029e0e2c12e82630501032651e83d5032e04a40be8a3b01e60d343bb876d0f7e05cc38f8a330f2a15440a080c90196109c42883ed022a0514472814901ae09d43b3842b0629050638f84e10ece100420182a904fa0c5444b8140869f0e4c1a3883506f9050651985510f2a13a438f814110ce14d41a5c595020d0bf608c882508c90bb613e888a85bb155436e8176842f1dc430f84228123024410b426f8a721c32129c055078d088e154834e807700ec5028a3e80a300b41a9403b941200ec1e88a3c8077014451e82d3007628b41d4837f05a6113c394842d0752015451a82e7053505363d9879680a30b4c01d8a2d07520dea01dca0500760f4451e404385a612b413d403b807628d40a6896512be113c1698a3b12fe28ac3ba856f0f6a195c51981dd0a12094c394842d008609e4111826f07660144079426f8aa21e5451d856f0eea0b4c227835105da28f4079832107f9094e515856f0eea28cc3ca81dd0a12154451d87b505de082413e88490d9a1efc02984e30cf610641bd40a9946619ec129405180920c8417c4043889e0b4c394842d044a15443ca8a3b12fe15bc3ba865702f2014402183b30ad20be415482eb0cee05cc0be843504f1010e0bc8a3b0086186c30a827502e6222c3df827d0f562122021ca3b083e0cd424382ed0e46010a029ca2b0ade1dd416e8724807713dc3948a35095a09e41a187df089e0b4c4af89531476259421683931022053432b805d00a628cc2a88795089e12b4169872914760d0c500895f085a1f7c13c839300ba1d543a886070cb623943b8825b089e28f41ea81290c22065c38f86810075014e029860701520ecc1bf40a9946615443ca8a3b0cae196c0548a3d0f7e0f5433d8197018a107a111c335032e0f5451e40f3947a0f54094819707061c7c06a81150ece09d4200840305522162054c5510f2a195c2ca8a3d06960f5409482fd0a81014e0be86e106fe19dc1d982a9147a0f5409481970c76100438f80d504fa15042da403b947a100420187af08d6126c137803b01e601fc02982230151196e51985510f2a28ec2ca864b147a09f41ea8129032e196c3b3871e8f5f0494328c2a302e913de1698a3507260df217ec27d0ca105360a68a32850317741ac82fc829b257c51a834705de09f441d8837147625fc32b87af14561dd42b781dd041205343e0885d10b60a0427b835d0c3621120a6ca2b0ade1dd42a88a3b05a20d34339861502e6138c13984590e4a17942f38145026e24fc36c814d13f6292a438c13705a1211607784288f5f0b4c1c9837c8e4b28ac3ba87ae8c7f1dd431f43f7947e1bec1fb44dd846602d472484dd1cba16fc1db8e590e9639146ec87249087057c21647d3838a05d23adc04906211a064a186808d3f28ec4bf890506991a0649e87188cbf1a0c3e98dcc89f71a7c51f405d9466017451f883913d2017451f86fb1476273c206442b8552100220cc3b30752192a110c175049a012418c421d87260e1a0f1c25509f5058e0b188448123088410e817480bb0b4c0f18419146a28f40488a2d00aa0f4439485b700b9106604883a91459105e1e8861084af28ac12b80bd090e00e420f817500fe0d52172c4e504e6035c22c41e385a6024451681e314690b8e0af842c83c70ea427582e30a0107863408e5080e7078c039414b893612641ac4091946628f40f08551068e024451587db0f2a28ec394897f05a615bc3ba87b5108607441e886570ace077451a82e5082e0d9420c83b311f20a6c275804100a20fb413c83d5032e0e0c0a5842b069a05144ec8578883315441a883fd0695105e0bc84e304f21d6c20f43fd80860ea414d434b94760bb4168833506da186c23d81770bfe0a2a176c13f02ee186c077424794121abc46641e1812207844218a33106a28ac46a856f0eea1ed43ca8551147a28ec0e883d112fe0bbc0ee827d06960824047879683c307841e88a3c83c328d4169844f02be10b4176837c811f023c51d41d3874e0dfa048c87105a602441d98a3507260dfa048c44f147a0f4443882d307fa1ca4216834706860ce451d897f0cae28cc2a887951086074451a84ad102210bc13c81e102520f5409287a7032e21ec328827d0db2222c15482750802219c048841703a6091c20c4651947611a432f865b06da0aa4328830b113216d243dc51f01a2109a1fec87105a61cfc51a408f8c36219c1fe408b8116023c0f7487190e20f4451e487789c205ca438ca3505a628f42c288ed146615443ca8351108607743d3815f049209042b3825d04c60b941ac83a305f1219e086811908bd218e2a6888490b309f418a4351808201541f5434b86a20d2c1f948579476218413a861b07f906262198188831f0e943f3818f0571214e30a834c90a31e5418941bd945a019c0de484f87520dea424c4d10ce609d2422c15b02e1210e50288391476273c482864f146512b602884ac9083057c130814e907f32c40f4461d814a187438647ed83e21fb2230c55108c10c066bf8300907b2e945158a2d17761564300883389260f2c3e348318f8e0f0c1e584928d67098435947ed874a1f9a3cec55111151df651b8d5d079a1fb2203c5370ef90bfe1d98698859f23ac4f5879d080d0a36167828c800719b4001821e83ef151417f41b583ee) (ReplayFast.packedGroup 6 0x143641c89050f9d13f651784fd083d142601a8a2e805f00bc0b84051945623542978050873f07c41cf44c9899228ba281c2d51465101e05680a30156101a27bca2d0ae223b417044eb833e068c6164169832205a2064c2bd0191014e0298a2e85cb0b94517440190be215a1a6c8350e95076612181d885f30274200401180220d32105c20b05f113a6057861c89bb212c2d243c7878e28ea17ec10d05f905162b78144882f105c51f44ad90a228b2245c83b0a190b5e16b8a3e890f15ec41144838c2228fa23dc7a7147d102e056857287eb28fc2058ae107e9118e2318a3281e70ecc07940438f0a010a146c3d70519089641d82248227003c089418f831e28ba0dfc01d00320722044c03f016d00ae044802b037d0a4e0e8829310da07741044233846637341e444658eea0fb213ec1df04fa26b4233444f8c3606da215c9d713b2292a18bc45712e50a6651b829914d20c5a20dc7850835108e12d877504750d9e51684f90b020d9a20eca2f0f02172a201ca2d0752015401e44018c4a14aa1f5c97f145d0d4e51b845500aa0d4c38240ed87d603b42ef43ff8c1e05c21feca2f0eea192430943ed945e192409a43d5940e212c1fb8ae707fd0f1e30f89d108510a76339829d08390e7e6208a31145e30b41f187e080d701ac1fd4399849212440ee86ce87170774248806c8447222c1118888870309f44f48466835320c40d4849283e707cc25083c8848b128c12240e7945600e407380b885f30be43e6435b82ea09341518708830b0614525435395260c3a1a7ca3b0fe21abc1b28852851f05c4147834d8c5e1a92199cc8514663284299432583221d3a0e2c6bf038a28c218cc3b311da0e0201bc03706f50be60f884b718961f9c33a42ed92fe25b2173ca2d07521c82171ca2d0af21b4a140cc93073d09761cc85c084af23b43ce41c998aa315c51783e3146207243e941d783e212dc62587e705960c9433a8c7d1922075a128c01900360074023421d945a09f451985510695058e1d983a90a15056e40a8e5a8293042c28e403585a600d20a2c7990a0504be3fa849c824720d43a4408d8622023418640f385520c3206bc279109d00ee2c2874c806b28ec01a8a3f139e00ec41c83f7146501461ae867c809308bc2654043930a18d201aca33006a0f4451e4035946a010c51580510092048c13387950f26057c5168055075200f401a4049889e28d40248795145a03cc42140499922010c5d28a351456014401d844f0cae1dd442180f3177630b45168601099207c425b819f031e322c3b586e518fa3214650866f03ba1bec2848d991d26376400584bb14760b946ae83c91b5e0f3471480d7076619d41df81e9040e131c11784cb00b601247148dd91b5e0f2401d804314561dd451a8051089e195c0ee876b0df614246cc8d5d079a2e940f884b7033e30b40c78c8b0dca31f46428ca10cde002c25d884301e62eec5168601099219d40f48207098e08bc265805b077e035c1d98e930dee1be451d82e506420b9c3e48761070a351c24583470c66353c2ec877d0f0e202c6d18dd11b6e373471e84dc80930c4402487c90ec2122c3628d691afe1e1c6dd8dd10d4e02d426c8d471a9e1df46d18db71b9a1a0c7188e4b1cba16fc1db8e591c7a3912091c835044a113c3ba82e311aa00ec32b81dd0ed6057c37b874b048e28b41d9863d00aa098417382eb005a00f4280824d024609e206bca35008628ac028844f108603cc51688510082010c5158a3b0eea28d4028844f0cae0b9401d81dd0ed61bec097844f108610bc219832106220e8c1d380d6825f1d843e485091b321b9463e8e93108610bc2198c2d025e28ac3008e291bb236bc1e48d5d079a2e940f884b7033e063c6458c85194219bc00584bb193632c40f48207098e08bc265805b05ce201c6a38bbb0c6613246b483bf1afe122c3c38d4f1b761df46e88da30d4e36dc05a8dcd09b21a0c7188e4b1cba16fc1db8e591c7a3912097c31107460e9c06b40f387520d6c17384ea81af28f43d38a490d4620ba028c44f0ade15ec516805507521dec17c837f0e520d1417382e900a210b2064c39304f21402021c043108228b2048c31b0642024202ec2eb0179010e02183d11479010e02e8a35008628ec0ee854d107605ec1c98189089e28f41468163085a10bc064883b013e025c0978a328193105c06488ed146615f43ca86f90fb609242418841029e02ec1318800819305ec51e828d02c6105c06b4043946a28ec1a780430192273c51986fb0b49032602188ed0b0a017451a8a3d069e12b414687df089e195c51d897f007603cc064817d02b604a41ea812512c20d944ab874b048e065c27088cf11a628cc1c987950aa21e7c1a881450aa21e5442880c509f2109c0d983330daa278c08340c9946628f451a84ad00ba0a343ef803b008603cc1ea8197089e056c216834f11da16140be82470e96049432b8a3b12fe0e4c30387950aa20d44064836d10c20bb423d40c9819205161d4825702830a8c18d831881e712b414687df082e23b42c2834f03120e4c13c8171043a2074177807900e60e8c1d3827d14660a44140879507e2192c12880ff0ba61d2c05d404380ba28d451e834f095a0a343ef844f0cae28ec4bf83930c0e00ec408804302fa056c1ea842d032e03cc4e789050b9a160406440f380ba)) (q (ReplayFast.packedGroup 6 0x1fc43fe85048aab28b42c284ac83c307843b381c10f3910567288e530a8610543fc41c98aaa1b740e4474f9b46124c2eb45ed8e9e17b23c5cbd10bfa2f3a0edc1e10ece292a017c1db005d0cbe00c801b065d1c4e6a3861c8de328fc378878a83931c4c0e4479d9ca2394c0f085f1128615820fbc73903ed1e3e35381ed9d2607b23b5c76b14591e36504834c8ad328ec517865712fe187c2b48844892b12546d1478b940a0fd21cdc51307351e2651983cb107d0e6e1cd81768f0f1f942f644dd93a2137230ecd4f0c391e163eb88088c3b17a430e477d86720e3440e43c594621aec1e246838d0638c23bdcc7d0e45126624d849914910cfe020833e8acf057c2b3425d84ba0e3443643b59aa20ed23b9c2670f2a08d2244c48d09111dbe51688ed0b0a1dae3ca86f280cf1154033414188aa01541d481408ecf39444a18e528eb728d41e68a36865f0cbc51a475583e21a94617475187c620641ef4633988218ca30ec61d0e9f35746b2430f83de2a5c187474b90f218823a4c2ed14751d1e0088170854b28ac2b78356802f096c3b88236802b28dc00b801503b60a92293c18d01b90ae615e8a3483e307c43f382b90a4e0b2a394c26104691c962f783f08e47202435484ea8d071a0c1e48dcc80cf28c402a826100cd1c861658c2c8e3f28b45dd860103291ba661683a4867f015419f425384a60d4210bc217145d0f861f0855c830f061c45388a302ed1b1616583de8d5332441ef408181021f9c15c8527103118ce0cc8c4b05721a946178818897328bc61683e30fd906ee25c81ba8c3b36043c345ed9b021e222f5cd7f0f11130e36284c28bd31b146b5454b8c66130a0f4ccb303d113ae65987cc899313ac64444b789d6322a0cfc19f19110efe0cf8c8a8017067c00543af89920eba1d2c4c9077d0a4e2648c8683e307c41d2418b83e212da040c18b074901f603e808105250b36166817289fb025c27e45358a6a28da028c57f00a10b961728a2a88a3281c3544409857a1142160c3a908110046160801085f3028417c4155908e055220dc98113f2235c20d44ab8a961be4255453391da187217ec2fd1465122e374848a897b22543e2830a84db28b45de85af04d90f562f480c0837712ec2f681ba8333062c25b418f946e30b40d1819f001606640c78c2d146e06641ea418f98fa322425d84c10666063c0c581a117750f560d1819f10222eec0c5818f0bd6322c33784c0833330b40d1819f0e3e28cc25e8c2d0346067c0058199097a28bc01d8c2d0346067c5de818b031e17ac2608c910a65066663e8c89097613041ea819f18fa32240cc8c91193d06660cf8c7d19120ccc0ee8249146e32d43068521049a28bc352805504c20af41d4824103320c421eaca3f07aa28ea38fcbbb0316063c2f58c8b09820ccc63e866f946632441e5866e8077282401d47198e7214da25ecc2d0346067c65e84bd057517ae0058c8b097514ce6458c9f0a6512f66488a33001612f425d83cb18fa3222150c6af12ed0a061508280819b03342f541518f160542382c393058e0dfa140c83305010bd6163827a848b091417a40f781ee039436a454f945a1b842a74655807e107a280c55111da2212127ca2d09f21e641f341159ca2394c4a2865502fe28ba087c10f022a0cd20e6c013001a093c0e6448987a2122224ac78d1aba1252228c3930a010ec61d881f588a207d2376c493037e1b743b042db800218aa0abca2d11da0c4a0aac70105b5054e5188261047105460ab815502a6054435c871908b91b563ff8a2c8da7096c3b8823a8d9f1d1c51946bf945e25fc0db4663868e20e41f944619aba28dc26184c70f8618ca229c9e908c106861c982bd08a506660d081991886198a152ca3707520a92331cc550d01101607284048b07198c3f885828d4b28c462083e30d0117b619987ea887f17b421f439f873e0efa282c6ed0a091a8651784e308b1130e2618d5d1ad11a263508a3c815318a405442cb83e20b2a274c7730a7627742744575906a15d2340cc4b0fcd19de51686e1105a05ca179ca2b06ba0bca33ac83510e912163fd84848a3b026c516879b0b6623b428e467389c6176a166c7c50f7a0b3221ec6bb087919be64f8cb48cb724ec4a08a4a81e303c43b0463d86ca0bb221bc627086d0c4e516879b062505fe36e817e8c771d7434485d8856325fc15842a5946e0a9438246358eea18d231bc55111da0a2a31ac6570edd18960cb841e837316842ce80dc821728cc3ca8551021504a6518812908aa06e230ec84d10c5013e1b6804e88cb119451745d3946e093422a875b0a690a8e12682a303dd14de29b85d289fb28bc4bf84e309f918464c589790e59179e51685e711ca0fc22edc61f0d090f9e1f38a2c87eb0fd451f45d98cae18fa2e9c5e111321e3a207c5ff13d211a2204ca2d0766154436940e981d21024207863680470aa403540218042008c51b82bf049a0a8c224870886c31eb41b08a2a8ba3144c13a882102ed004601980108b8328b42a888ed0f2a16141f8417f8aaa05fc0e445bf83ba17420e9c2bd03a50fd648283f48b6b28bc51d861f12fe15a41dc8844871702141c543f593a20fd22d2c2c7108515ce163873e83cf28fc0f3836a8ad328ec30f897f027514d62ed81748a5700d4517451d8aa20312286c9e90a190dae51f881f06d5) (q (ReplayFast.packedGroup 6 0x6043cb40e3879203346cc869d18fa2e940c5819f197a28c43d381bb06661fac5158a3f139e27a441c840d08c208bc7148daf099635740ef823f146a0af41e68e3d1a8e1bbc40b8523039a0ea42b282610f463994211835701c60a8a0e6c34b1b5e0f240668a35197a2e9434e8c7d146228ac51f89cf13d220e420686010d9a28f422a82bd177603cc3d282dd185a07ca071c7b50be103364bf8a31147e273c4f48839081a1c0437e81df047e2ba451a834b057a28ac1c687df145a1544113856d0e520dd40e683050592173419b87bf0c5e0ecc12d861b05a2199c2a08699056a038c43288690199089e5158a3f13d220e451a834b057a273c2068a3d146211543ef80f3146a0d2c11f8e29185a28ac51f82bd0fbe2e9434e8c7d177632f451686010f4a36bc4e789e910722ba41e481f307ca0b7418a87c110e103ce51680ab015a181429b854101e61c3c38f41f39a8e376451a83cd197a2e940c5819f18861e9c19987eb0376130c6ae88290602132c02d8e3d050235442eb85ed0a461a9c39a84db0fea203434386831c6212d472281b1044e12cc32183b70c1a128c64881f2869728fc501823e853f0ecc517864d145a1e6c2a889e90bce058c1a5829f0f9d08fe51f8a3b107208fc519405194561b34517864d11aa102c2ae86bf0c361854028834c87c328bc3c0865887371efc1ba4139945e19344e7853b0dd61e0430f81390f66184c1cd42f38d721af41f042e79456394472985430be225141794003997a394472989450006124c64882e685e7139417946598cb21a5226fc6a7045238a426f45eb87921a1a113c2270d6117566a78d650fca1752166c36505990a66154829885cf28ac516860105cd178e31480f8811b36dc34383c8800b28b43ca856f000a0d7403882c101190b5616a8556899f36bc2f584ce894f1f1418a443d8bc6129c21e4739837a326a394c511146d152616e883c88c728cc2a4873908c51bb60cb81128d9f21ac1b686628a7b1b3c29e450b945a23b42854153946218bc0a945038c1a140a0dfc1bf0ec10e9663e8c2d19220e945198a2f0dda1f1a38fc04100e1174e12d8775046d035e16980d688a70d0c1a2862f0e510b9e5d28bbb0dd107c6515856f0eea1ed201bca2d05ce0ea401b41c988a628ca00fc18b18fa067c61681f10666321451787f9107e072400f81e28033006400d85d28ca3090c38f41c5824e07121adc31103de0ecc154855b14650a8e50187aa82eb28dc151817486a70d6c51b403d946e28b402a8353007a19423d2cc7d185a07c46428a2f03c607ec3fe42a5945615bc3d282a48ffb1c9c3068c7d0e461c9c281c50303910bfe17f8304838b07140d747f998fa20240f447ed833e002a3f3c04108e10236020808c8eb72ef43ad8a2c8fc3077416b47df87520c122b4c54705c1133e26785690792148a3edc3a306fd1f4e51f81dd06d5035e0b2816701ad1d6e078875a825f04bc0c147a582c61e8a3adc4970eb51c7e12585dc8bf331042fc8a3087bf2e9438f8a2a81e331f45d282cb07be03c451546c58f4a05da16acc7d022a0f7c40782d50c1a190a0f4c6a903d117e65178c2d07c61b12292c26506b1091612281b089bf38c429287bd09be06c42fc84b281e306a405380f089b31a1c7148e310a4a1ef434184d88f9f186c35f47cd92fe19344b947bd9c7a136a358c4b51cb21ac23d5cdd90ad103c663e849301e20a023aac18b0ea9100e5168261080500ee01d8a330d391bce48282ec8d630edc25981b080132794004460984ea18221fac90507ea1ac4176469b8d3628fa348c7351cca1a42349c9f90d25197e47686f2865f0cbc32f41c1838205da3d3cc2d03e11d9e73284ae87731abc1dc87668f3f39741db45bd9476241c2de479d876e1e0a0f6ce2903d919163e483c90c891e3e714853e8d8f397472286c70f07137437843bb906a292c1dd89e304ad0be617c81768bab36bc38985230d4e08a46d185d481f7173c07d84108e930f6c3a447678b4e21da349c8d30f061a4a2eace291b5e38f46db85050d4e1cd426d86830ba91cb671e88270e6a136c27e81b107de12bc72f8e451c620f240c1403b807616fa341ce3d1cbe3914341403b807628ea2eac4fd0ba91bc61f781b083d71ff40f586ae8dc736dc3ad87d08dbb020461646978996148c02d878e8d2313f472e85d58baa06c226cc4df09b1175625783ee8a3b38c428e456980b61a9c26b873509be397426cc1b1095e12ca0c1cdcd0305128e2518e5a844f089c26c4525844e392a05ac0b509b1147605a8e4a8a0b36f46e944cf9b76133a25dcdbb1ba5002e00584ba89bf3a4426f44b59d2212d2259ce91096513f674984de89bb3a4c25a43ef9d2612ca1d7c08707dd09be051826e8573026c27e42938dd613720fbc1f71465019e0338a3082830af40a04285812e026428e41e3837a0eba008c00d002106f60f88292818708bc266403b946e28f422a8285145e1bc451981e30076141451682b90752015402b8525018628d42048141068a0d0c31781bc83c728bc3b8897f0c3e195c06a89dd146609bc51b8569145e195c3718907121228d41c98811057a28b41bf85510f2a078c1d980c4850b28dc01a8a2e84df02b41374269893609a41d841b383660a1409582670ba914163308a09145e25fc10b86970d221cb42dd89071212) (ReplayFast.packedGroup 6 0x18ac1578e290c2638c43e486c682c30f246d78ba5031631f40cf803d09720ccc5158a33147628bc0218a35146e0af41d487a300ce32f43f58d5d1b3232141f18c2d147a00dc0ee812718820b2c39187130a460f340dd84c7045e132c1288051177a057464880f10bae368c6db882b045238f43fa849d03061fdc26d8d470042087c41a864d0d9a102c2ae86bf0c3606b40c98e331c8a397c0ad879c82bb399451d803d145600dc0ee8a35147a094451b83a9057a0f246d78d991aba0f345d284b9031631f40cf8a33145e010c3d18067197a06ec263822f0996049c64283e3185a3104165872306661fac389852300a2351c28b8da31b6e20ac1148129093a32443ad41299c521cb2028c83514561e8c517864d079236bc51b8a331b3200dc71e8a3d00a21e6c2b880d902460db43e485171b4636dc415822909ae38a439a8e5d0f0612bc73283d112ba103c22d827504ad049e51b82bd075209a402a848108a60a6c1b5848d0ca1019e41a8a2f12fe193411287930af60ff431a877508ca06e437b86c513ae1abc123827f0d420b3201eca2b147a00dc5188a2f04c2077451b805508aa09a451d8a33146a09441d482bd002a108c18887a3063e0c74027803d0aca08d411d845302ba05640b0824b0486194424c848d03ce0f0448289cf09a61d22027c2bd1462098402a8779100e0d14174862f02520a3a01eca2f0cae28c41308a3700aa115451d8a35145620d42bd82e503e600f40c0812700ce07143cb81af045a0e0c02741f38cae08943c687950dee18fa0eac2b30a19070e3f888d50d5e14bc29341b9945e1dd430983ed0f2d0656518864d0c361adc35f404b92fe195c5158775006e28f451a8343068a18bc0c3817302fa185413c82c3083e012c3998434830f05e415c86ed04f105362f18172828320e448289cf140a193a09bc27513ba1b340dc85d0823309542bb86da819b28bc4bf89dd019903d62328796806f28fc01b8a05147600dc51f89cf10720fdc51940f38d9a1c32067c6eb0e6e154a01bc037146d033629d81c30f5a09da01bc0371465020e5d28d4703a901c615e83890fb500de51d8a2f006e2e9434e8c7d147e273c4f48839081a1c0437e81df047e28d41a582bd1bb20f2465e8a2b07c619340388a2d177a201c3ef808d11ba36643668c410eaa102c642855d019a36bc041878b032a1dec0678a3f139e20e451a8a2b09de05cc3df825d0b19033e06782670231033e0c5819f0eaa0ccc3f587130a4606ec230822f099a1a9c114847708e2256c3888e65192232a426c839f0e9e36da066ca2b147e08fc51a834b00e228b440388dd072220e44e789e9081a077c01b808d057a1f7c1d4864d12fe1c0437e89f7147a020c0668a2b09ca28d402084ef019e0a6c33e8441010e096c2118265012203d42e640cd819a099c07940cd8d9a102c2ae864d08ee11c44ac8711033a1904338877f01990466211861281e7108c17240cd8bf61172041ca3f1072273c1a5803700e228b45158a35057a1f7c366880711ba102c2ae864d02ee186c35f4071806e193451f89cf13d220e420687010dfa28d41a582bd047e28ac3cd80cd00e215b41ba87bf01c6201c3ef85c911ba0974366855f0816163c0bb861280e303345158a3f139e27a441c840d0dfa1c0401b879b0aa219344bf81df146a0d2c15e8a3d00e20ea43ef87a301b21e5c2af861b09f2219c1984071819a00dc3268a3f139e27a441c840d047e27f44fb8a3d1456020c3cd86230aa2179c38086fd139e20e44f484570892116c1cb8275062a04b40b984f908ee01c415682c5026e1c440c34083946a0f345158a3f139e27a441c840d0dfa1c046ae869d18fa2e940c5819f197a03343aa81bb098e0ccc3f5803707c6321462083df0ef620a4180834b0f36188c15e8dd9047e38f407985f1147e38a404189651cca145c26740e38f7e1e6c32689fd13ee273c41c8a2b01c61e6c2a8864d146a0af441c89e914560c141d985410d320a2c15a82f309e60b6435f40e38d9a134444c82f3000e05dc2798477056a25643a540078f3619344bf861b08b60cc4003867081b328ac27287b509e610f421180d90535001e08c8006819b28ac51f89cf13d220e420686fd006e154432681df146a0d2c15e823f011a03341ba82c90f7e096c3d9861304ea0bfc26840cd947e28f441c89cf13d2103401b879b1456115451a82bd177603cc3118cbd174a062c34e8c7d033e28ac30086dd06661fac51f89cf13d220e420686fd0e02357451a83cd0376131c2f8823f069600dc6ec8e3d1c52020c4b28e651a8e1bbc18084cf0a2e1e92046c64d12fe28d415e8a2b100e0ea43ef82610f46108c1b0814c810725fc15b81730b9a188430d881a806f28bc51e8a3108aa28d41a582bd006e0f240668d990d3a31f45d2818b033e32f45188c430f4e06ec19987eb145628fc4e789e91072103437e8461045e077c0718721190a0dd43df84d107ca1dec38984cd112e224c44c834b047e0b24616825b12fe2ba44fe89f71bb20a74272833b06c6259c3598e65192220f46d785d70a46368c26f808c806f28b401b8779075201542b180830619038e51f8839139e033451e89e9081a0d2c0718140839b2e945dd87a4828328c422a81df146a0af45158a2d006e1de41d4826102821acc0a987a30806020c211822105ca))))) (q (q (q (ReplayFast.packedGroup 6 0x7c41528c7d0be201546ae8e291a8e1304263804900b6135c09481b107de054439a86a70a46205c377801f037e07a20b9c7d102e506d651d8a2b002a28b46ae8a35146e0f345d2818b0c022eec36e83bf185a037c00585711a8e130426383c91b3228bc0f98cbd0fd61bbc40b80c311aa0d5c51880371c7a01440e681dd0aae12043e8825b10260b9c6d78db7105608a426b812903620fbc0a88e290e6906be0c586dd077e002c06f84c10fd6152c02483c8835b1e5431d419d8e6a05420cac7f709b604a40da819387de1e3c0b041739b6e141435387350f7a04a40d883ef02c217ac29f41619cbe1d9a0aece5f076d056e72e84dc82a7397418341519cba1d9a0a5ce31094905166a885e8827339941d641299cca13f2093ce65096103c618084ca81bf06f43a240d98fae1d12044c0891455035e13381a70fcd02361e8874880eb197c516406784da28b45de85af0379013e4ff804e801323e40044061861e28da02bc9810d25000e51d8c7d002a28f47288e530826000a02acc2d03c5005600a8037146a1df451b404f93220b3a00aca2b145e0054519804f019e275441c87810a7628dc51a83a9057a1e8c13b84e50556110c2fe8057146204e451d40518a5a20d446a8a2f0f0214ec4ee83e112fe00b4366836508161ee40b9859705f1013e51d8037146e0ea451a82bd009e00f451587a3002a28bc3c08a3d00a228c432680cc809f28d451b82bd075228ac00a8a33006e1e8c01e8a3b145e195c29d89dd09d210742728276807b20d4398402d93ba1e4200aca37146600dc51e8a35145628ec01e80151072050450189cf13ee1b340ee880707520af43d183bd0722102c2398343068a114c0a98a2f0e16157435f81970c361e5c309825b0efe108c109820d04ce0994048808705360374020867108ed005651d8015009e28bc326897f174a062c63e819f09720ccc6428c2d1bb228d451b82bd0fda28ec1e483cd1aba366401b8a3d1a8e1304263822f00c2351c5d2818b18fa067c25c8333190a28bc1f18dd9146a28dc15e83a9147a094451d83c9079a35746cc803714560ff43e481dd0ef2201c3d1873100e20d0c1a281b906da01540788e6507a2112406b841708d210b424d835905e200b40ec4061997a01440ee87eb188201c416580611cca0f4422480d7082e10b403a8525047101560ee8a37057a0ea4134805504c218bc14d824105d2194421a84e708f5013e00a8a35146e0af41d48a3d04a200f45d2818b18fa067c51d83c91b5e0f346ae8a331b3200dc71e8a2b11aa20d450488cb117e32f402881dd18821d543858c85066606ec3f584c7045e132c5178c2d07c60b2c40487fd0e26148c6a38517009e368c1e880210892105c6db821f1922065441585f90452124c3fa849d03061fdc26d804b00ce0db41048469081e0d0c1a2849b0c561fa415786510c261824384406787c628ec63e83c9146a28dc1e68d5d1b322e9451586cd0f2e06b406c8bbd0325013e73283c91b5e00f45048cbd174a062c63e819f146a28f401b80510eaa0ccc3f58d5d1b32310461682cb190a005451783e310121ff43898523146e0f340dd84c7045e132c0ee88cb057a0ea41288a3b1466351c28b8da31b6e20ac1148129093a013c5178a371c7a28f406c87c903d9013e648875a802b28d451b82bd075200f401b8a3d1462015400a829b00a2282402740619b5e132c71e86ef0baa205c3bd811500cd01460ee8126809738f47198e451cbe056c3ce403d947628ac5178043007a193401b81dd146e28cc51a83a9057a1e8c0258839120a273c366840b0aba1afc0cb861b0f2e184c12d877f0ba601443bf850d0e0212a44e78905008625fc32684d3054219c406e86410b1e0572028c77901ae11cc3e6820d0ce219aa025ca35146e0af41d48a2b0f4600f4517864d006e077451d8a3d00a21de440380710e620d0c02583d10892035c21682af05e2184c3d9802d0f2e07641b6814b08d1012e6a38e6500a237645d2818b18fa067c01e84b90666321451783e3185a00dc0ee87ed079236bc51a8a37079a35746cc8a3d0982131c11784cb02c228d451b82bd075228ac3d18051006e1cc4732808d06da201c1c88779068a0d0c6ec8a3d04a22e940c58c7d033e00f425c8333190a28ec517897f07c607741e483cd1aba28cc6cc83fd08ca1f2413a80dd010e03c4134845500aa1b7c1308061145628bc0a28a35146e0af41d487a3006e1cc41fe897f08ca1b1413a8775146608943bc8a3d08aa1b7c0c3804b05520d9425e83150562171447288f90e2a262c0a8842a80c30a6c06f82a901220ba41488889041e0a3c030840e811b0f246d78d991aba28d451b83cd174a062c63e819f007a12e419987ed0982131c11784cb1bb2321451d8a2f12fe0f8c3268c2d145600dc0ee81b9011a32f462087eb05961c8c2ea4161997a049c3f58c410baa0b2c3bd415d89de0672078cdaf031631f43f684c1098e08bc6168e3d18820b2c3fc86ef102e019e714869680a30f246d78ba5031631f40cf803d09720ccc5158a33147628bc0218a35146e0af41d487a300ce32f43f58d5d1b3232141f18c2d147a00dc0ee812718820b2c39187130a460f340dd84c7045e132c1288051177a057464880f10bae368c6db882b04520f443268e3d0fea12740c187f709b605841048343068a) (ReplayFast.packedGroup 6 0x28d451b82bd145e0a943ba8225006e07740288347068a15442f3897f0c9a28f4088836501c2042c1b689d715a62764232827502ee12f43e283b311f222243d182c5081e21cc1b1838309ce021c2ce8733041a0f9c11687b681c325fc32686cd015a15740bb87bf01c1050e3c281e8822328ac3ba8037068e0054516879b0c4615442f3897f0c9a28d451b82bd147a05e427c84e306ce09e41d586d111f2189408987a30abe1e5c4eb89d90a31042e33d814c815b0a742684055806e01441a38015145a28ac001879b0c4615442f38a2f12fe193451a8a37057a28f428584f7009e055c1bb85e500820a6c191805513ae276421582c5131618442268919036d015602788d512fe106c36687970776157432d898b089901465158015145a000c3cd8623145e25fc3268d5d146a28dc1e48d99079a00dc51e80611bb201442f880ad1456005451680030f36188c51b8a2f00c201442f88dd91aba28d41e48d99079a2e940c58bbb0dba0efc0058e3d1b5e015441b883b0c9a28b42a88cbd077a0ecc1b3825506ca19ec2f140559c52351c15d84c70092016c26b812903620fbc0a887350d4e148c40b86ef0fd60ccc63e861700a902b60ee836b1c5236bc1b686cd0aba19b40bb861b0b7a038465e80ad09161e04339819a81c3186c4bf82250eea10c438b8684815b2e940c5801517761b741df8c7d066638f40dd87eb098e012402d84d7025206c41f781510e6a1a9c29187130e4e32442874051946a0af4515835702c60142030ca2b002a28b43cd862312fe193401b8a3d11aa20d428581dd06d60db436687970aba186c0db402d8c2e14ec0cd8255005901563cd825509f20eac1de4053815602b40b187a30d8901461ca83848007000c51d40258dde205c29181fd09ae04a40d883ef02a21cd4353882b1bb236dc50487d1197a1f72001cc431462366451a8a37079a2e940c58a2b002a28b43008bbb0dba0efc00580371c7a28bc61680df079236bc0018cbd03ba1fac10380251bb212041218d5d08c2012402983471922014439c83cb13ba1c6439386cd0a92007a029cdd9174a062c5158015145a18045dd86dd077e037c3f58c43146228d41e680371c7a28f41b583bd0a22123410183a70d96073407087c7003d01465d2818b14560054516860117761b741df8c2d01be1fac005820708c201246ae8c431c7a07341d2801e804b2e940c58a2b002a28b43008bbb0dba0efc61680df0016000c65e87eb040e28bc01b81dd1b5e0f245188d99146a28dc1e68e3d0ae223540288357039a130c0248e290902096c1738d5d0e26148c0fe84d7025206c41f781510e6a20ac6db87d11a8e155a00cc1dd057a15441a2834306ee18bc24082350ee6098c1298651053500166db84d710561a42001c015145a28ac2a88a2f12fe000c5188a37006e28f451a856f159228044fd877503e21d9400283db07b22a841eb8019068a0d1c0c3828f02221ccc39589d715a60b7c139841f00a615e413a86151246051c0a18119088a04b43ec4019946a28dc00a8a2d14560af45178795054a00dc56481dd03e227ec5008a090aa225fc35a83bd076600643e082d1127e24e4171401980a605dc271843104aa0442002c0030eca28ac51b8a2f0eea2b24504897f146200dc51e8061068e061c08889dd14560054516860117762e9463e8055006e28c4517897f0006282451b8a010eca01841a38e291aba27ec0f8856f0aa21e542f3814503ba376451a82bd0792062c36e83bf185a037c62183df147a11546cc83cd001638f41b689d7081e19fc64884190216075c0f48019000a20a4103821f098a0d7c0124111945e005451681f1146a28ac15e855112fe1b3408880530f4616841604111844a0d943cb843102221efc08c4061947a28ac01b8015145a15bc3ca81dd08f628d451b82bd0aa2115417782090fa619741de83810936123c1d982c10832042c1a886d906ba2b6c15487c10262018443581970c3e024432887a0828b15440f081db0be21d04203401f828a205c29186a704521f543e88db70d0e007a012cd5d028a205c061805b0faa1f443fa8813093e1a9c26b86450e6a04a43cf86f0803f1fdc26d8129032606c2001ca3b145600545168a2f174a062c3008bbb0dba0efc61680df036a0f246ec8a311b32002c01b897f03ba36bc00f8cbd0fd6081c01283db1c52120412d81b90ad63574230804900b6000c4ee87190c3e06ca0dcc01f145e28ac01b8015145a07745188025036a120412d8e2907b62e940c5860117761b741df8c2d01be002c65e87eb040e36bc4bf83c91bb236646ae84610092016c00189dd0e32187c24581b38b7a16d2001ccbd146a28dc1e68a2b002a28b43008e3d039a1c4c29186a7032a1cd434384db1b6e04a43e881b10faa0fbc0018150804b007c65e8015145a28bc51e8a37036a28d401b81dd1b5e25fc2a88dd9146211541e680710902096c12582431aba06e430f820304020fcc234840f02260d141a18499051e09e43178733004a10940e581b283732e940c58a2b002a28b43008bbb0dba0efc61680df00161fac10383c91886366471e81cd0986012438985230d4e08a40ca86871b6e1f441d287d4803f28ac00a8a2d145e28dc0da8a35057a36bc5d2818b0c022eec36e83bf185a037c1e48dd918860f7c6cc83cd001638f43ca856f0e9a)) (q (ReplayFast.packedGroup 6 0x28d432e83bd07660a7c2ad888b056a15b41ba800709e60472030ca2f0aba113c0bb404b806e28f41e88a35146e28bc32681dd089228ac4e788390d9a0b1c00a8a2d02be08f40708475046a0abc0d381a50f66184c1ad813d0d8a0c0c3d1400b9456000c4e7803710721b341e489e9002a28b42a88a3500120b1c51e83d11b322e940c5860117761b741df800b1c7a28c4621844b0b4a28bc616890509e238a4219842f01be006465e8dd90fd6081c51b8d5d08c2007c6d7804b0092082c02d87130a461a9c39a84db1c5238f45158015145a000c4e78009146a241400c8dd9079236645d2818b0c022eec36e83bf01be13c465e87eb04161c4c29186a70e6a0f3402888390d9a32442ac81a90faa1f446db86870a7e01c463e87190d1a27f40304071946a37640af803703ba08f465e8e29079236645158015145a18045dd8e3d147a01c4648821b0822020c72c849d0f3e12840a9824481c328f401b801f03ba28d41e8844b0b4a10bc21982c706fa01c43658499091100be39a8db702a21a1c093853f0362396409c4009945600545168003139e241400c88390d9a00bc00480e1146e1e6c0aa80f3157615b451784a912fe1934028837501c61efc286836f0f9a1344096867105e6156c3bf845d0b8e1c4423840f39456000c4e788390d9a28d451b82bd002a28b4017879b0c46014c0bb8a2f0f6625fc3268aab0dcd038601b81dd1456000c4e78839146a28dc36689e902820af400a8a2d005e1e6c240825b0f6628bc254897f0c9a1eb4067c17704ea014c302856b06e500be5158015145a000c5188141107200bc482868d13ee27f438c89cf0d9a0182056c127027206c2030ca2b0a76000c3758015145a00dc0ee848104b628bc4bf861f019e073c0bb873b09ca109415588d9067501464fb8042805f30b45178ba5031628ac00a8a2d0c022eec36e83bf18fa0ccc0018037146a28dc5188141197a1fac0dd8461079236643d28d5d0e26030c0ee89cf120a00646ec88390d9a27a42a88a3d003e0af422a83cd1c7a1204038824b048636bc02584110a461a9c11484d7005d006650185710031012e0bf83e50636088a017c18b0dba0efc63e8333197a1fac38985230d4e310c3e387d50fa236dc34387f702a2049c0d881391cb238a429f401991aa134c0914003806e28f43f08a3b145e28ac4bf805100061e0430f80ad054d000e5158015147a006401b800307a228dc51a8a2f00a235741f183c91b5e077423d8d99174a062c516860117761b741df8c2d01be07ec6ec83cd001638f463e81e303d2081c2308049005e15bc65e80710f4a1c4c29186a70452012c0ee82bf07a2057c2b3801f00c1012e62082810faa1f446db86870fee136c02584a10fea1272017c019146e28d45178a2b079236646d7801500a22e940c58a2d0c022eec36e83bf185a037c00583e318fa078c0fd81e9040e11840248d5d005e31040eb87130a4637643538229079a38f40708051146e000c51e803707a228d4517864d14560054516879b0032188c0ee897f057e089423282a504ea05dc079834702221b341b2836d0216103c25340f3945608943268a2d0aa228d410483bd0d9a0ecc41b836700a9038665e82810faa1f446db86870fee136c02584a10fea1272056ca2f09ca138c3c086170f66095409b4061847a0d6202ac3650215014651e8019006e000c1e88a37146a077423d82bf146214ac0af8567003e08f4219842f00e22922017c037003228f400183d103ba11ec51a8a37057e159c217801f0a56057c11e843300e2292200cca3d006e1f8451d8a3d146e000c01b8a35145e25fc41a8a2b002a28b42b8801902ae01043cd862311da154415f844900c219341a2834306ee18ac157830d026a0aa43d4402d9cb2057200cc015145a23b42a88003146a28dc51e803707a228c45158571057e14ac0af8567086610bc00f81dd090608f400c85dd14920e041d182990db1000e51e80370fc2000a00fc26309360e9c0fa40039476000c00a8a2d006e28ac517864d12fe00b41a3801f13ba187c38c86cd0e39007e1e48a3700a236bc6cc8ba5031628ac00a8a2d0c022eec36e83bf145e15bc01b81dd005a0d0c1a28c2d01be002c65e87eb040e000c23080490ae2376432683e31aba28d41e68e3d147a31f43d2801f0f8e31043178481055e324430986e90926329c3b081f9022600ba016ca2b00a20054516856d0ad628d451b82bd000619740168a3d002a28b451580510ade38a42b88dd9079228dc6d78d991aba28d41e68cbd174a062c5dd86dd077e31f40dd84c70092016c19987eb057a0dec01b81dd06d612341d380711c7a351c37788170a461a9c39a84db025206c41f7815102c20dc429f86a30d0e12046db8c4119221f441ef850f05a90146517897f1456000c3268015145a1e6c01b862300a20d1c02a89dd09161e0438c86cd0aba176c271819b06ca1efc056405581c232f402a8dd9002a28b451580511b5e000c3cd86231aba0f246cc8a35146e0f345d2818b0c022eec36e83bf1c7a31f419981bb0fd6131c02480f3145600dc1a38015145a1e6c3118a35146e0af402940f38be21e9438985230d4e08a426b812903620fbc0a88e290e69038601b8051068e28ac00a8a2d00061e6c3118a2f0eea038429d89dd0c3e03ca070ca2b002a28b4001879b0c46) (q (ReplayFast.packedGroup 6 0x774519824904a2005c124814f04c228cc0648a3d03ba0d1400784e7024a033451a8a3107260ce41a380d90d761adc35c86bd01be0ecc1bf804f116a237c51b8a3b0856035412640df849212fc0a78261019228f40ee8345001e139c0928a3514620e4c0be83390d761adc13a8a37100e093451d8a09090e1c0c0e1857481b328c425f86610726049451b824d147601fc072840506aa00fc22c4017802e0d1400784e7024a28c41338339068e0ecc1bf804f116a237c51b8a3b0536010419f80d70abe115c4c586bb0d7214d421580d4802f005c06b832c802f04ac51e814f04c228c425f8661019a28cc13383470d761adc13a830b055228dc38483a9002d03563cb8702802f005c14d40cd946e0af451a40c984f228d41d08a36816728d46a383cd031e131a055c081146231041f180e2811731f441f850303d1019e63e8199033e18cc1998c41146228bc61683e31032050a016c4a1029600b202bcc41029a28c201dc18301bd00b60ad802d007501364158daf1b6d00ee1f781b080171f5402887c30fa1002613a887f01a1001e0268a3f03ba00ec518804d147e28d451b8a2f00161adc3268a3b12fe085c519824902220af41c98135007e060405580af014a002431c824d05ee10846a3818f197a310461681a30d4a12dc1f18ba7059603643f5854b05f602e471e8a3d0f6638a46d783cd0c4e1b4c09c826701ae115c4c8855f0622022c6ae817501ce051405983b30a521bbc07e8a2d177603c42a8820b07e2155c03387871bb20c2402d8006809b002c51b8a3b13a228d415e8393145e186401d8a31030202bc05580a50c9a28ec34f897f001209240e88135007e18e4401401788ae0cfa005c017009a28cc34e8a37146a0e4c15e81a10e7e0dfc1a383b3145a154401d8a310f360e4c517864d147625fc30f800b13ba21ec13a830b111604c44f589e302ee144c2e88539087e17bc12480b9007e19540a98282802f00ec6208a2f185a068c35284b714620f8c02b8bbd1032036451685af1a8e01341e48a331b32005c71e8daf0c9a28ec7148293028e03ac5d38cbd192206bc10587eb1062187402885231b6e07f4415873509b604a40d883ef02c214fc0974057809a28cc00b803b145e28c429888ed0aa21e6c02b8835009e193451d861712fe187c4ee81730b7a0ee42d3819b04ea065427c82570616262c2ef89e3026205fa033c57f11961212026ca33146e019c519804d147a28ec14987e080cf19e419e8a3f0d36274451d404d802e00ec5178a310c9a28fc0ae8a3a802f28dc1698a3d146600ec5188a2f0c9a28d40d283d1026e00ec6208a2f185a068c35284b70cde324451e8a35146e28cc077811b079236640d283d11a8e063c1e6839305a638f41e58daf146219341f18835002e28cc29888ed0aa200ec518879b072628bc3268a3b0c2e25fc30f814713ba16f42d385b3033600fc27c80ed0179005e5168bbd009a0324085817d03ca05943c480170b6e152c51d8e29019a10e4024861f13ba055c5d385bd01aa1f246ae80670326048c2ab81fd0fa2135c6db882b0e6a056c0d883ef005a14fc0c1849d0fea057c372818a826f1cfc0d08705068e0d141a18a2d076618ac3cd8551147625fc30f89dd10f609d4185888b055204c42ff813d02ee04ac09b824903ee077c11b411b94661f840d240ef945e28f451a81a505a600ec518864d0dd627a423189d5147606744bf861f052624140e887c1078e1cfc14680ef068a11f408d41a5947e1bac41c858b13a228ea0ceca3b0c3e1a7a0c3c84b030d065641a89dd032616ea066c03b146228bc32685cb0b6203320c9c275117209dc33a85390be5062e3c9865309e9057e65e85af02bd04de30f877104dd019e033880f192204da0c3c8550a35051e41a89dd145e187c3c0814681d303a40d540e781ce18e41a9417f8ac207020b9c5310ff5057e648883082bb280c1fa41578492039a0aac0870b5602220a9ca2f13061af4213414791aa0e743cb40eb8f261b94504897f028e13d2026c04d01d505365178c2d0ea1051e50485890b0e12120a2cdc31b8a0c9c45088a9086e24ec14187b2827328c4326845b04921c1a09bca2d177a16bc1e14135945e186432341239b3218742ab8d9909761b8a071c81901c500be2ab87130a4600ba08ec9e90c6d00de1408036823718ac00b411183ba08da085c633188228c45178c2d07c620643e540f39c520672071c7850d5213aa021c9f90085038650481ac81bf08a40ca40cf830602d428e812902a20fbc0d84083865228c2038ca2d0bc215a2028c3b50929012e29f816080172774366800a802b1f4426b85230031002e517864d145a1e0430f800b083a033435f85470bc214dc46d88d90b26046c35e847f002a0b8201bc687076a12546db402f8d4e1cd426d812903620fbc0a881610f920cbc29f40199bb21a9c6d7802e802b23e4525400b945e25fc326868a801328bc4bf8060800f36640b94003800628ca002c3c91a8e18746ae85230aae07f43e880048007000c5158015145a001c01b8a351476273c4828a37057a006418440079476000c01b8009001628d45158015146e28bc3268a2d139e241400c879b09e2012c25488390d9a27a41638007068a0d0c31582af0f66184c0674007945628b44e78905003228bc02884a9146e1e6c4f4855102aa) (ReplayFast.packedGroup 6 0x23c373855f03a200fc02086070dea05d2016c003146e35740598a351b5e0f241e68d47000e003c5dd8a3d00ca019c37780f11c520ce46cc88170a4607f416983d106860d1431585b7085e12fc0a78449145e28c41f18c41185a06241c98a3b006a006c5d381dd18fa28cc6488141082e00b400184bf146e0e4c0ee800f145a0e9c0e988ed0aaa0104186829b04b20bac19082790dea1eba016c7bb03ae155c3e8804d1b6e01741bb83a31bb20d6410d868700f60d7c28e80bd0fea1ef401c849d0f9200b202ec42f145a1c1447685550b82010427f805d053501a62a882d30f6209d44454065946e000c2df852a808728b42a28724806b000c02185bf145e00d451b40439462141c0078a2d146213cc010804300ca28c451786bb0042003c51684f304e201a423880030036029405380430b86034c2fa887b06c604243ab84bf02ca059c13c8a35072615cc14482db0b4d01a60078a2d1462010c279800f14620c4c519406587d2011e2a88a328087000c1d9800f145a23b43828a34807b165428f875708b1008600181dd0492003c516826700a61b5c518401b946e000c00d8a310b7e142200dca3b001e28b400d800300a6188c2cc856f097e0644309401b9476006c5188a37000616fc01a8a2e803728bc0078a2d0006014c51e803d008600842b78017146e0b4c4bf801b00c10086001800703ba09240078a2d04220b5c0108a330df60722021c03d000628f40ee8a3700860b5c33c84511465010e51b82d3007a010c02387a3058228ca023c7c1147a0f440578047000616ac04380430f82003c516800712fe02bc01e87750ade077412482a704ea093c0cb8615041a095410c404783ba09d436780dc8087000c2d185a90b3e1f040078a2d000e014c51b897f05a602bc01e87750ade07741538275032e185406e8835008d00f601e82c7146900f60328003097e05940b3800f145a28f40ee803d05ae14540c3811d146500f603280af000612fc0b2816704f2003c5168a3d07a2077402182090cba09d43e0879710d600f42cf83b3146615441704065800612fc0b28167001e28b400b897f00c217842a384f705ea28d2029c2670f320a1a023ca2d068e095432e837d09f202c41f3836d0b3e21aa021c003001e28b42b78571097e05940b382f5146900ae00d8a36804314f4519401b80a6058c01e400f800628d40078409146d005e3328649097d003e51a8017147a28ec1c980070492003c0328279004e10140148345005611bc1ed8343145e18ac1a3833903ba28dc1d4880705360c94126845700da28cc18680870552006c00381dd002e11bc1248a370726003c0328279004e10141a2802b005228f41d4829b049a01b40438a33030228ec12885cf079a201c23c8343032218bc31585af04ea022c023401b861622d406e4017947a003c1a1834506720d1c00b801b06ee0de4034828704ce097c1328a3b00d60db4247848d08d628bc3178a3112fe064451b80210bba235402186cd0536102c2ae804100c211dc3d685ad0efe19c406e406b800e0924034828700360de41bb80170726003c0ee820d00da017c13c80c7004e0302034ca3b00d2006c007837906ee005c5178191000e0774124897f146e01ac00d8343068a003c3178a31146e28bc4bf8231002e0ce41a3836d091e11ac1d8802111aa0ff407a406b841a065c02f804f04f20394014873c80d3006c1a18345001e08c400b862f14620ce41a3800703ba09240c0806d14760db4247846b146e0ec401088d507fa1e5a010c24907fe182c03180e88037068451b4017801e0d0c1a28a2f032218ac5198a3b002e273c06481a1146d005e0038343068a003c31781dd004228cc00d807f1476173c517862b12fe0604043839303220ce41a385af146e0ea415e8807079a011c045827501ba005c45a845706160aa4034806b061a11ac0148341022e09e2064c9051406134c379408b945e28c471e8d5d146e31f462084c9185a068c1f1868106660ce41e48daf1b320d1c1fe8ba71a8e02cc16580490f0a022c37788170a4603345048a31078a161425586290d5e0322066cbbd03ae155c3e8804d0452135c09481b101e60fba064c4e10c79011e1a18345001e18ac317852106720f246d78cbd192235740038c7d1882132461681a3146228bc1f1868106661fac6cc850f0e4e1c4c2918a37079a06ec26380491c7a351c2ab87d1009a08a426b812903620fbc0a88e290e6900ee19c83c91b5e357462084c9185a068c5188a2f07c61a0419987eb1b32143c39387130a4606ec26380490f4622e45d38d470bf2155c24987d10fea36dc026849d0075008601082bd146d008603f839306860d14007862f145e18ac023828700420ea451b40219466021c518879303220ce41a3802112fe28ea023c00f06860d1451781910c5618bc19c834704ce28cc023807f010e0e4c010897f1475011e1d48a3680430dfc5188a3704a20d4c12684570536116c02084770d7609d400b80dd1475005e45c88b712dd003e1a281dd029e12fc1308a33146203240be800f147a139c09280cd146a0e4c33086ff002e10ec51d8197146e09441d488071412031c027808700fe011c1a9802108ae16ec35786f903d5031e51b80c701ca1cf2027c39304920d5432a80c0802f28bc09580c9147a053c1308a31097e28d43308393019a)))) (q (q (ReplayFast.packedGroup 6 0x1352014c001003225fc00185bf1462141c44a806080430f2465e8003000e31f40078bbb0332067c2df863306661fac0dd84c30036366438980c3002e0d1c41c88351bb21cfc02d8d451b5e00ba00ec00f0006001c00b801b000200341e48cbd18fa2eec0cc819f0b7e18cc19987eb037602ac2618d99146228b42c8859b0ae2376438980c300b6135c2b88dd91b5e148c35387351466054409381b107de20e44e784a9073621b200cc001000616fc5188507050e099c00784e50c461aec2cc8458801b16fc5188507050e099c5168e511ca6150c4a28a37001a0ecc476800b0e621e8c36286230b32184a006c543145a394c728894506ba003427985f10a8e01c427b859b0d8a0d1c28883931469003615a8a3280170af451a40018036366465e8003000e003c5dd85bf002e07745188507049228b40008347145e30b451d8e29001a186c00c8d991b5e0f2463e8199033e18cc19987eb037602ac261804914620f8c5d38c410146029c3618a371aba38f414087130016148c0268db703fa1cd43de8a350fea12740c1853f02c2049c05681b11cb20fbc32184730089006613a80291b5e0f2463e8199033e18cc19987eb037602ac26180491a8e187429181fd146a28dc6ae83cd0aae1f4402680b51c7a1cd41e4801902a2049c0d883ef139e0324519400d800628bc51d897f001e16fc5188507050e099c5168a350726009c006804710f5003600d8d99000236bc1e48cbd0006001c63e800f177606640cf85bf0c660ccc3f581bb03ba28bc61680ab098601247148d470c3a148c0fe8a2d002e0a1c51d8249146a38f400e8905146e0f34010800f145a2eec00180070492077400b8cbd0b7e0a1c00d8d99000228ec63e8ba7146a007448a8917188236bc1e48c2d145e02ac0cc819f0c660ccc3f581bb098628c42838347072638f46a3861d120a00346ec8a37079a0ddc1bc802712fe28cc2a88285027e32441b2866d00760d2427681c70dcd008672984d7025206c41f781510e6a013401040299ca6249472987c912460f3c3978030803b28c42838347145e0e4c71e80271c5225fc61683c9174e31f419a802908e61ab4022801d13d228ca00ec5410aba05dc51b810d057a035c00e40299b5e06640cf863306661fac0dd8a2f185a02ac26180491c52351c30e852303fa28dc6ae83cd0aae28cc3e88551009a36dc09f8c910e6a19b402b87bd092604a424b81b1093a0fbc0c1804a801b0124714852303fa1a9c0068a3c804f1fcc037401d9b5e06640cf863306661fac0dd80ab098601246ae87130a4607f451b8a3107c6310405781810a861adc1268083147a38f422b829b09ae05d41bb801d00321f8c140800a804b154412b80591115008605587d10aae3572000c0011469003639a87bd025206c41f7815102c2045420a80370a7d000651d8003000e16fc5188a2f072600b41be8017147a25fc1c383b30042329c0ee8507097e09240078a2d1c5200040be83d900be018c1a0821500fe003441c8a03120a11b4379831707f6232435782a90a9a0ebc13e8532801b000c00381dd0b7e28bc00b8cbd18fa003c5dd8199033e18cc19987eb037630b405584c30036366451684670bfe36bc64883c9106a012402b85410926351c32187130fea0144291849f093a08cc0fe80ce800338a400180070b7e28c45178393005a0df400b8e3d147a00341f1800f177618cc63e8c41185a20643c28cbd0332067c19987eb037602ac2618287070e02540108ca7003636640ee8507097e092401c807f000205e40148027017201ec012800307260e1c049828700f60ecc1be82670b7e28c40ee800f145a0f6c482890712120d941f9848308ce169c0c686d5091e28dc10e80fd07a600d2012ca371aba0f346d783c9106a012401289cf019228ca012c36b06da123c24680fb0bba351c01282fb05da074445b84ec8073025405d860f00f605a40b6822b04d500d60c081748003021c00185bf14620e4c1be8a3d12fe0e1c1d9828704ce07740078a2d09ce05c41048001006a241448484670b4e17fc5198835146e154412b868900ea01f410e8867080100d600b8a3d0006141c51b828d03a220d427688b711720bb2006c003072600b41be83870042005c00381dd0b7e28c42838287097e09240078a2d001a004c0bd807900e60a240b4868f042a00c404485b900f6024c0b78a3b06da065c1f586e70b0604141b28103027617d2016c2bd146d008601082bd146d008651d8003072616fc00b8a310a0e0df4517897f0042280c48286f307ba1fbc0ea8a328043000c2df8a3114760e4c00b8a2f147a25fc1438387012a01dc0ee8507097e0924007836b03fe02ec044860f0dce00b4009802102d100b60018393070e024c0ee836b091a123c143809507660df403b82670b7e28c40078a2d09ce119c2ff8a33106a28dc31b85010aa202441e985f505520a541f4402184d608ac0b6401b8006001c2df84bf002e09241cc838f010a0e2c02f80210006001c14381dd0732065c1c783390b7e28c42838267001e28b400d8571147a0b5c18c80710c4628bc51d89cf120a25fc09d8060804302dc013816902d6048408f401b800619e451b4017806a008400d800303ba003c5168a3705a628ec51e83d1089228d41c98a2f00ca25fc5188017005a08242b98835146615441c080690302) (ReplayFast.packedGroup 5 0x189432a83f1018a00240068205081e052200cc00f000a28c451e8003000228b451987950226065c2a8800b147628bc4bf865710f605640a7826303ba05041ec8483049205f41c985d9029227ac4f1840f06da123c10285bd016e013c370865507e21ddc3b685f7030a13fa002c0051465002612483d5016d0016001800509220db4000800f145a28d400580170a0e014c51d8019145a15441b3817b145e002441b8054803328f40018005091a123c248836d0002003c5168a35001615441b38393002e141c0298a3b04920034517897f0012027404f857d0df2089425586d5075e153c00e867702aa183c31680bf0bfe010451b86e709ce03dc08080ff057a00642fa827507a605d43e0813300461112004ca2f145a15441b3836500aa00243df84bd05a2006c185886f025a00643b4875c803728bc44c82750aba00f2006c003068e20d412a873f02fa0b0a004c97f0c3610a42de867b05f9001671e8c2d0006001c63e800f177606640cf80810666005c0008a3b028207745168a35147a0dac1a2834305ae36640058551079236bc0048dd906f20ddc1b4876f008228dc6ae829b079a02cc19080490ec21f2464880270a1e0f6441f87471c52015c4078004801328f4001800718fa003c5dd80811922143c0cc819f0666006c00b8001147605045168a3500160e4c0ee850700a60f246d782d706d636641a18347068a009c1ec84e71c5200340048d47146a001c63e8bbb0ec61c543b58ca9146e357441f87470166012402b805b101e00ba004c0210ed21d5c2be8a2d0aa20d9c51787b30c7a0154096830b001200f413a4021946a00cc516855106ce351c1e48daf000e092463e8bbb0ed60fc451b8d5d0e8e02cc0248a2f00ce015c02d802f101e32a433687610e3612f407e80f9023202e2006ca2d0aa20d9c00686d9004200743b286f9025a18f45174027802e000451d8141000607741b58347001e28b451a800b0aa20d9c2838053081e003436c801d013e04b401087650c7a28ba010ca2d0aa20524068803c803b28b42a8854f0cf6052200dc001001e28b40018a35001615441b38a3b00a607741ed89071212198c207867b0dc2192a00cc595027e036c0bb4015868e20d4288400d94660284054400b8726009a000ca3b145e30b47148e3d001e000c00380170036000400683c9197a31f45dd8199033e16fc31983330fd606ec05584c31b3228dc6ae87130186002c46a8dd9146a351c6d7805b079a155c00a400b801e000c00080070b7e28c41438267003a006400d81dd0a0e28dc005802b1aba31f45dd8cbd015625fc12480210052037404385ab0b5a1b9c1538797032e)) (q (ReplayFast.packedGroup 4 0x281436440059466189c195845e800328d400183930002005451b4001946e002451e8017000228ec5198141001e28b43ca800300160e4c0028a3103ba0af4008827b04f21614504876f06d60db400383db09ce05ec51783eb0cae0bb407086af069e0a2421887c1008605da003c017000228ec519800303ba00240028a31002209e41c982bd070e003c13d8a09145a161400385510f2a002c1c0800d0db21d7c33d86f9025a18f4517400d84f20e0420c4007801228f40008a3b146605040078a2d0aa21e54001800b07260014518800703ba092404c8097013605e42c0854f04f212b41b58041146e0db424782bd002a115400f8511048e00340008003072600240bc8279001e28b4519800b146e14445048581095a032c3348a3d011a28ba006c3810db2041c01282a90302219c42f81ef088e0244126807f0429002651e800f145a28cc2a880010f2a000c0058393000a28c451d8113145e065c32b897f001a031420f8753146e0054004400d947600145188a3d000628bc4bf80010cae044c0cb8013001e28b451985510f2a002c1c9800d00121d4c3b1867b0c4a0e0c32a83f1120e12f42d180bd021e17d2004c019001e00145188a3d000600045168a330f2a044c0cb8551001628ec517897f0cae21ec1ec8013072607743ac87650ed2) (q (ReplayFast.packedGroup 3 0x28ea000ca3b000628dc51a82bd072600245168a330aa2006c0ef80110492003c00680230042005c003800b0476004c0128a3104ce225c4498665000228c40048a2d1466003c31386c1000a262c0414001802a20140004009946a000c51b8a330342007c51d400180020022008c0010021001e0008006801f00040074023800213ea010c00107f1007e0008630803b0004206401b80020a5a006c0010019006600086aa8017000400540178c06000a00aca31112a225c13a817f13161d0a009c3b3117e0dfa004c009147d004641c8a3e800f001c51f400f93d228fa006c905147d002e4fe8a3e8013154413a8698800f) (ReplayFast.packedGroup 0 0xa33001e0044000801d0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84000a05000000000000000000004000010084000000860100004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84000a05000000000000000000004000010084000000860100004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000a05000000000000000000004000010084000000860100004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 44, 53, 54, 59, 86, 91, 100, 122, 204, 206, 213, 215, 230, 235] 0x84000a05000000000000000000004000010084000000860100004000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
