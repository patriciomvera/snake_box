import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x63e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa1d42a815) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be3446788f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742d81d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba35462895)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x420740c815)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc21642b849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7)) (.fork (leaf 0x1822844f821) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619431843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa25449815) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x10d613424))) (.fork (.fork (leaf 0x109151) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(finish h)⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa33462845)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14224447889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc29833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622b448831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1161bd)) (.fork (leaf 0x1b61742d81b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da374668c5)) (.fork (leaf 0x1ca19431845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d432855) (leaf 0x13583a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822e45b899)) (.fork (leaf 0xb215c29817) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1742681d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1d439863) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043c841) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a233448851)) (.fork (leaf 0xfa1b43582d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x6604c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1a432863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x102a03) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc778df)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842f851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15623445883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x15222414809)) (.fork (leaf 0x10d1a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea19422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2dc53837) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc5a899)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e434839) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21c434865) (leaf 0x129822))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba1542681d) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11518d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c436831) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c638a7)) (.fork (leaf 0x2022043f871) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b435865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5702e)) (.fork (leaf 0x16629451883) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2644b893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae15429813) (leaf 0x20238440861)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc3583b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3584b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023f4768dd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10f1c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1161ed)) (.fork (leaf 0x1a224446889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646a859)) (.fork (leaf 0xf61dc39833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf617c2d81b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c64869)) (.fork (leaf 0x19226444809) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3746688d)) (.fork (leaf 0x1ca1d434865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x105175) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822e45a899)) (.fork (leaf 0xee1642b847) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x105147) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1aa334648c5)) (.fork (leaf 0xc217c2b81f) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x11018f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61d439833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x15a29416825)) (.fork (leaf 0x1da2b44682d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21642a819) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18622c41803) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43282d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da374688cd)) (.fork (leaf 0xda19431845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43a86d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e470881)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c851) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6989b)) (.fork (leaf 0x1e61ec39853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023045e8b9)) (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1aa34c62895)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a452889) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e43a839) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de3446788f)) (.fork (leaf 0xe21a432849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a631461883)) (.fork (leaf 0xc21742681d) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c437831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec568ab) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021fc3783f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b43584d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x4e01c)) (.fork (leaf 0x14e29451883) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0xe619431843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4768d1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec59893) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45a839)) (.fork (leaf 0xee15c23817) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x108133) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3184b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x110a1f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1a224447889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b859)) (.fork (leaf 0xf61dc39863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2581b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10a139) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19224444809) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b635469853)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11620c05803)) (.fork (leaf 0x10e1a5) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3346288d)) (.fork (leaf 0xda1a432845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x114197) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10e1dd)) (.fork (leaf 0x1ea1d432855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45b899)) (.fork (leaf 0xee17c2c857) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x101147) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f45688d) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12622c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1101d1)) (.fork (leaf 0x1da1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x73066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da344668c5)) (.fork (leaf 0xd219431825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x10617b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f899) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1021842e859) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a626c49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61cc31853) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda19426845)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x118a2f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b2354698c5)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca19422825) (leaf 0x1288a0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22844c889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x16e29c4b837) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023846f8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e2444788b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x131832))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043c871) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e234466891)) (.fork (leaf 0xda1ac3282d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5b036)) (.fork (leaf 0x1662ac51883) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b234464889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2644b893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec5589b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61ac2d83b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1151c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1a228448889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d4598a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b617c2d81b) (leaf 0x120810))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de3b47586b)) (.fork (leaf 0x11e23445883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1b432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc39837) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ae1642b847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x11718f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0xea1cc31833) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d45683d)) (.fork (leaf 0x1b61742d84b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c728a9)) (.fork (leaf 0x18624c41803) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1da3446684d)) (.fork (leaf 0xea19431825) (leaf 0x12781e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021fc3d877) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5)) (.fork (leaf 0x1c22844f891) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e31c61847)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe618c29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045e8a1)) (.fork (leaf 0xba16c2a81d) (leaf 0x121892))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2444688b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10a16f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be344678c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x106a0b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a859) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3446784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x18e31461883)) (.fork (leaf 0xc21742a81d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c437851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21642b819) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021fc3785f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b435865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x87)) (.fork (leaf 0x1c22844f821) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce33c63847)) (.fork (leaf 0xd619431823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722d44c839)) (.fork (leaf 0xee17c2b847) (leaf 0xb6565234))) (.fork (.fork (leaf 0x101133) (leaf 0x1d239452865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4781f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca33462845)) (.fork (leaf 0xbe16c2781f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3345686d)) (.fork (leaf 0x16224447889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61d439833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf617c2d84b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x102139) (leaf 0x1e23a473869)) (.fork (leaf 0x15224444809) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca19431825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10d197) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfa1d432855) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe1642b847) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca334628c3)) (.fork (leaf 0xc217c2d857) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e27c4780f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1d439833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21642a819) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x20220438861) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xda1ac2682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10614b) (leaf 0x72064)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba344668c5)) (.fork (leaf 0xd219431845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e440879)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x104a07) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61ac3184b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842f821) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16626c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xba15426845)) (.fork (leaf 0x1762d459833) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1b616c2581b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x19222424809)) (.fork (leaf 0x1722a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca1d432825) (leaf 0x128820))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722844c889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e42c839) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19a324628c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2444788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021c434851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043e879) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c234466851)) (.fork (leaf 0xda1ac3284d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5a034)) (.fork (leaf 0x15629c51883) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x16e2644b893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x134838))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda1ac32863)) (.fork (leaf 0x17a2e45a895) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da39452865)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3582b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1131c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1181ed)) (.fork (leaf 0x16228448889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2d459833) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c54869)) (.fork (leaf 0x1922a444809) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3746684d)) (.fork (leaf 0xd219422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722644b889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722dc53897) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822e45a839)) (.fork (leaf 0xb215c23817) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca334648c5)) (.fork (leaf 0xc217c2781f) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x11318f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c728c9)) (.fork (leaf 0x14624c41803) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b42682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xda13425845) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b432863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762cc5589b)) (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0xf61ac2582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c460881)) (.fork (leaf 0x1822844f891) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x10218428821) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc59893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023045e8b1)) (.fork (leaf 0xba16c2a84d) (leaf 0x121812))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2444688b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea35469855)) (.fork (leaf 0x108a0f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0x1021e434859) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1de3446784f)) (.fork (leaf 0xe21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1742a84d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10f18d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c436869) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762b45582b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21642b849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233464851)) (.fork (leaf 0xe21b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4f01e)) (.fork (leaf 0x15629451883) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d232463889)) (.fork (leaf 0xe619431823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c4748d1)) (.fork (leaf 0x10e195) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722d4598a5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3b472865)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61bc35863) (leaf 0x12b826))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xbe15c2781f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10e1ed)) (.fork (leaf 0x14224446889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61dc39853) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2d459893) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f23a473869)) (.fork (leaf 0x15226444809) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3346284d)) (.fork (leaf 0xea1a432825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13225c4a889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe1642b817) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca31461845)) (.fork (leaf 0xc217c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x10d18f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61d439863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda19416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b21642a849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x79072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a23346284d)) (.fork (leaf 0xea1b432863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021f43d875) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f460881)) (.fork (leaf 0x1c22844f899) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842e851) (leaf 0x12581a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61ec39863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea1942a845)) (.fork (leaf 0x1e62d459893) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045f8bd)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15626c45883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea354698c5)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x130830))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b21642b819) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043c861) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b43584d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5d03a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d234464889)) (.fork (leaf 0x101163) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf61cc35863)) (.fork (leaf 0x1722d452895) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e324638c3)) (.fork (leaf 0x10aa13) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762d459893) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b616c2984b) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13623445883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1322240c809)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3344684d)) (.fork (leaf 0x1ca1b432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644a889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16e2cc53897) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722d454839)) (.fork (leaf 0xee1642b817) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61b43582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe17c2d857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3946686d)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439863) (leaf 0x132834))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c456831) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c72869)) (.fork (leaf 0x18628c41803) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a23344684d)) (.fork (leaf 0xca18c22825) (leaf 0x12789e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d439855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b21642b855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x85)) (.fork (leaf 0x14227c48821) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a25449815) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x202304588a1)) (.fork (leaf 0xba16c2681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x10c16f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43b869) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82e6a1820b169e1e3c6a24235846a2d52271c243169913865a481ef008e0c7a1d2cb57074a136e1af8ad889ab326404c8c9a89a33a347508ea303c33a4c74a8e87178239fa0eecb4903ba02ac0f044cf836213360de81ae89771f7c5a544b39ee614247ba44b1877a0ecc0d744af811e06ba24dcb5715b2301c570423d87ae08f2126c24d1699043e214810f085d12565a8836b00aa2d4c28084f9027a039c0d74491821206ba242c855168a00f407a405380a62d22236cb530a9a130427c4469817a03040c3446595222a545a982fb06c510962b08a9316a1108e4f589f916c510864b9870513810d7e4b9835e883325c44e144179f8e17ec7e4440f969e21a43de884888032e6c0f1402f805e2d121ffcd7d1b250ff64fd89cc87f7143c5b043f79f52076c7d543f1974e0a1a1f7cee3087e3b921eecf731eea29a453581b087b70ae408f43d19d6e3b2a1e6cf2b03ae3cb21dfcfcb077d0f064018b4c875b0eb47ea43bf875a3f4a1ddcb0916062d8a180c30116a50ede584886d16650ec62048bb708150ebe7df85e51f810eb67e782011fa10e9e3e287c303590e963e087bf0359079e0f38b48874327ec4e2438d925624b45b1438791862d521bdc4fd176e13fa1b7c289169d0a161428b4e86bf25c40d6435d840218321adc28f169d0c161a0830486af06dc3da87550e9d0d565788ada865f0584194432b836e1d543c0874e865310f421c81ae86432aec18fc1e116910c6e1028ab916122cca18bcb5715d22c0c1884315923e3004491431395e22bcc202431195c22d5a184c92f125206c2183cab512350c1619d81868607048c09281ae85e701e407942e787320e7c0d742e39fe24002119c2331c5d0b861198e2c85bf08cc71542dd846638a216dc2331c4d05960b28d4085b3059469f42d582ca34f2167c1651a750b260b28d38843f087c69942c5843e34c2161c21f1a5d0b0610f8d2c856f087c695422184423452159c2211a250abe1108d10854f088468742a384423432149c24119650a061208cb084f709046574279848232b2138c15f192108e611c8c8084db08e463f423b847631ca130c23b18e108966318261044a3152133c26118a109965a0831284c71c04426423d87b6061a11ace411186390a119ce2303723892116c1dd1691088e08a802b023501565a8836300aa0daa110cd09036e342a10fcd271a5205ce5a48173169a1db45aa421d9a2e2e6468c420b9a8635140d3c1a71691059669a81cd1a6d03fe07f8cde821b04346778cdf04160434117824119de05946518cb3198a04346788ccd19ad082e65b8b911971059666f8c991712326a086c263021a090465a822f194e08f464b8239190e059410f8221044608b410e820b1ffe3ff460b420b8416309210ec21d186508b61198c3c844708b462542218446316a10fc21f18d5059611a8c78821b0904117815f047208ec6648ccb196e32e46598ca3194a32646498c8118e60434112822118a631546278c4302ca3102086cc6318ba0432131cccd19b509861308c3f03663102130c2211885090665481bd195508be0af823d1929057e1208261045e08941108c6518ce317c6298c55189e310c0af8c4084c308ec63a42418472320a11ec23d047608d463b423d8472321211dcc6d037631ba11ccc7b036a31f211ac21f045e31a210fc223043e3162111c22d04463122116c233045a30ea119c233046a3ff47fd8c14846b082c6114233843a30c2117c21f044a315a10fc223043e311a111c22d044630e2116c22d045e3fec7fc8c12845f082c610422d843a30ba112c21f0442311210fc223043e30da111c223044a3fe47fb8c10844b082c60f4223843a30b2110c21f186a08841118ff51fe63032111c20b1835088610e8c28843f087c1108ff71fea303a110c20b1839087e615821d9682309a105cb3d183108160048bd70015080e0048bd5001508060048bd30015076e0048bd10015075e0048bc9001507560048bb1001507460028b73000d07360028b71000d06f60028b6f000d06ee0028b6d000d06e60008b6b000506de0008b69000506d60008b67000506ce0008b65000506c65a18b3f16bd06be5a08b3d16b906b659f8b4316b5061e59e8b4116b1060e596800a830321e4005417f8e8a000a0bec6f1000d05ee35a800282ef1a9400341698cea000a0b3c67100050596337800282bf19b400141558006197c00041538006196c000415180061964000414f8006195c000414b8006195400041498c8200220a2c6010011050e2c580088283160c004413d8656001209bc3290009043e190800482130c7c002410785c20002082c2df0001040e16d800081df0b5400040ed830e0012073c181000902be0be8004815b05ec00240ab82ee0012054c1550001029e0a98000814b0544000409f829e000204ec14b0001026e0a48000810705140004081815e0012039c0ad000901c6055800480db02a4002406b814e0012033c0a50009018e04f800480c30274002405d80da000202cc0670009015e031800480ab0184002404580ba0012020c059000900ae02b800480530154002402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d004e000801300050046000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x9e43298e9a84f308d42988e84846b08d413c82c305b638e211ac2351ce109e632182790ca237fa321c6410c9e37a2320c5fd0c96374a2fec5190c9236f228cc5190c8a369a28cc2c90c863652277c1b91176249446a888885930adc1648d7e856f082c15b8d6a84170a8c1058d56899f06d405e8079041e01d218cc3bd126e25041d984ce84cf17f418c4225844a338c133864119f50a8e11282a309de33921d7c519075d19b628c866c8ccb199433646bb9ee23e1235acf711f051ace7b78f828d633d147ad46af9e8a3d62356cf0909a91aae7708ef68d4f3b8477a46a59dbe3bd2351ceb71d991a7e7478ea48d3b3a4475246939d223a9a345c2dd1cf508ce6f982328d1337d411946839b92377233ccdc71bb919de6e48dde8ceb366c6d840d781ae362a338c0d71b1108963388225197d19c665d8cd285273f6414942d99fae0a4a162cfd91fb90ace7eb8fdc847308e46b9426d847235c206bc23901ae35d211dc26d1ab108e633882b305b20b1411d82391a4519c61368d5c8cdf09b46ad42939fb60a4a1d6cfcd07590ebe7de83ae8cdb3eec1d746679f6e15c228ccf930a3119967c8851889d33e3c27446619f1a13a226acf1b09a90b8678c82e08cbf3c5c32f84f51e49197e1e68f328cb73b4432ccebd0caf3ab432ace970ca73a04298c2351cd90b7671f82dc85ab38f416a42cf9c760b3a284ce37058508d616d85310a1238d411a8e448a13142472945319cba397a119ce0504650b0670182c0854f380415345159bfa09e216dc65105b614546fd85311c15145628a8e188ca33794327cdcf0c9736e4324cda30c8b3644321cd7b0593359c15bc20b1aa50a8e67c82668417190410582c9056e346c67b82a28417082c6a3464199c213be65d8cce84c3313c13042e3989a0982149c2e3052613bc7f3429385263fba171c2e30c8213bc7f2464185263fb228cc5191f4e13cc7ce451987ee3ec2274c4e91f4a13cc7cd44e987ee3eba26ac4d509ea3ca226ac3cd1e6d0b8617084f51e4d0b861e68f3485bf0b7c27a8f2285bf0f3479842dd85ba0b7c11a8e4c85bf142472d42dd9cba399a16ac2d505ba08d472542dd8a12396216ace5d1cc90b3e16782d5046a392216ac5091cad0b3e72e8e6285870b0c16782351c8d0b3e2848e5485873974730423384660b0c2988e128587145471042c185c20b042988e108583145470f42a785be0a9c2988e0e854f145470e427985ba09e42988e0c84f3145470d426d84da0b5411d8d1f058509b61058d4a84cf099c16782c1054e3472133c20b1a91098613c84d509d209b413082670a3112460dc8b5106d6015424882e4820b04145a980ef020e103419784f882af06dc0d0817102ad18fe0dc88bb111118f61408b4e8c7706d403c83c900e90ede10283b68c73270c5f189ca86f70dec5a940b1837a02c231bc801169918d63ed8b4a8c671f845a546318ffe2d32317c1b9111118865258b548c1b080c31d460581ee2d12301c849169d18064228b4e863727e418d45ff83720b922fbc8f916a117a647b8b508bcf13e45a945df836e055a2eec1b500e903c60788b448bab03ec5a240f381e62d122dfc0f5168903e607c8b448b7b0d8c5a845b1836600b20f1c1e316910d861b08b508a0314045a944f789ee2d4a27ec4fd16a513ee27d8b52831307340c441df83be2d22034c1bb00d116b60db874e848f091c5a6424984922d32122c24516990b460ea82d08b4b092c5a645a186d62d422cfc8f116a1165e56c8b568b27212c5a745918fb22d2a2c5cae316ad162656f8b568b0b2b6c5ab428b85162d3a146c28d169d160e0da86b68b03211c5a742af90862d3a11dc2af047633f428fccf519e62d14095423b8a3e2d146668cd1047632dc05d8cb88aff0ab4148457d868a0d2c0c3457b969205bc0f581e68af30ae402581148aef130c0c34575840a188c32345198a3231821d7c3af1f8915c61d78fc28a3f147c67444e989d2323226ac4d5193915865a680970572138a2adcf9f156e3e822abcdcb101a37322aac21f09561c9408b454f83a206ba298ce09043e381a292cdd91bb6372c6e68dbf175a36da291ce9312623a5215fcb4501e62e3407842818e02210a13dc329078611ec20641e583ca2d22138caeb15d22d8a120cb5315e60bec27c422f8cfe23c2110c7810f1206b210fc2bf169108763c5878d035905960d9867882bf02a40838186821b04645c3811e81ff10ec21b8b6081fb271460289c081af08742918165043e08e46928221050209c4086815f045e09046828cf31a0e32dc66680fd196e33cc64480d7168903f66488ca501fe32dc6798c9901f903fe6598ca11962331c66b80ff19d509c61388cc104f50a06666828119ae33b40868d068a47082c6a7421d9ac2357c291821d1aa1148e11c8d21058a0b64159c20b1a9908e615985230a3e33b411c828119b1148e681851f19ce337c6808cf5172a33ca28fc23904f7333466a423b844a32f211cc22504e2330a112c27b0a3e148c11c823b0a320892291c4e9191d147e26a8c9e8a3331740298c5e8a2b38540ea8e168a13393c0e88e5089eb3c7c2558f1c89e72d4c7ca84251f2d0ebe1d78b5289df3f841018fe285273fa41028fea850309c4663829309aa08bc6514271850213bc274827089df135465044e99912322c03fc07f1689) (ReplayFast.packedGroup 6 0x254e2918b5092a33a4c5e08e948d9b1b34368494f894e014408e494d9ea620524a5c051169125263c58a72928f1f2c53e484390862d124a2c137035d250e5a68db50aae36fc6ea42a3968a3334151479586061e5249fc96b12de06b249ec0330b7914966ed85251b6a36fa394c30f078a1ca249dc18708d216c2064c0c90bb924e63d4888487f73dcc7ba84b307f524d66e5881f1b9924ce14b81c2925b2d14178892b924e1b9a2eec0930bb9249e05980b5030d248e5788904923b21747aa49198e0e1c140d6491585f22422489c115171a045a488c48b13a61022487cb4f0e0e23c2486c42f177210b2484c40d1706101a483c2f9035d241644d8489081923c60a8814b11e22d3a47ec48b138523c642887490c0123b63d88af115c923a65a88b5305f61252471cb4903c62dec0f248df8e12233442148db8912225a46bca9114fd1cd604181570e69234602b80450389233e301821f03cd23360928b44918f2d1442a80370b7d22be0b181c49157214442a81c282c7058c5a948a98e0e0d7a451c8a3114b088c08781ae8ec739fc74e8e9f0a4639ac32c475f8df61d7a109c76304262d32451c123011a046a44fc3c3018a12743ed489d8626226e17d8b52912f2d4417d854b0b7922560e080af0385224e093812916c1223e04a863a911306640e0488596ae22065868ad890ff11f424789ca85470a8c3f3487d88062f0c202487b93f621e638089c088b7122c255845b139508ee4098d65169235440f9823b1ada3602356c77d0d591b4679c877d0da1197e3be865e8cdf204c33745098f221422167c791059d190640982610c8237b216ac79105a91a2e3c8868a84db204c1364877902608ea105c2611026082a11cc813047109e6409879104c209e2360c26110261e4436045fd902609842fe453184c21e44409853085870984409879105863aba325c2611026192a43ac261102619046f342c99026098416442b79026098415b42a39026098415142259026098411248739026098428c8dc08ceb035c33a486f8ab619921d7c55b075d19b62ad866c89d3156c27448618ab61982358cf390d611abe79c86ae85c31df417044d58efa3c2c26a485f9e723d0242ecf391e85216637d8973138121260cf81a3030d0a365a7828d17260d6a423c5251047367c6d4481f9046207c0d84845852e066c0e0484381f22dd4302483d92ce25a40d6483387860ca41d8482f9d260c6474a482b86720cfc0c3482788fa0ec23e0cebb07de1f02412c26110263594164481b8f521ec45a6821305560d6a40ac55b1eda1f1c35d866d0cc220461d68667077e20423d5c21d14e51d8e3d58b4a8ce32a443b140d7902619c406b81f31ac5035e13680d690272d4c68b81631a31156e2ad8b5484c309845a2477d8efa2d12408cfdf05251e4e5a780b705621e4a0e9cb4f03460a5c0e98792901f2d5c401cb0d062120065a280c1052e00c4079472d83d61cb23f7c48b08fa18e23f6c7b90e9a06ba3f5cb0d15c91f9e67a812b19e51f6e23e84768f9f1bec37f81ac83a7010c01881d303910cae0d6876b0655010e01885b0805f00bc02185b08f9710945a947c9961a2d523acc7590bed021e04380768ecb2d3c15587648f8f3e047ae8f6683ff35dc0ff8d788f8b17841ae47c38bc618323e0cec31dae3bb2112cccd04490b8e03e871284c30b8c01f82608f3b35dc3ce8d788f7f06343da47bb8c0a011407947b980fa10f41d841f39aee07cc6bc47b5835e1c4c3cfc03703911e6e15982d88f3336846d44797841a083c0c34795811602c23c9cb4f052e06341b747919c620c04719478f85e2061a3becf0d091e3c3a3b9cdcb103e37323b8c09908511dbe402876e8eb32f642f4413f969a201c3ac413999ea33cc09c813f035d1dbe4058b628edb3b6c778407780ee17723b2c1a505091d8e1108a748ec336a46df428b969e0a145cf828a8ebf1b5c2c1417d8b2205f425d47458e8a2d32061c0bf0186061a3aec8510e922132123c247173609223acc7690c6d1d5e4c784288ea32abc3a7ca8314f907260e18b9703911d3617c843908191d2e25080b908ed1d263c1877f03591d1e33f81648e8b1b3c40483c187822fac31847438bca16223a0c0c50de91cf62fd85968e77087c155860284f72d4c17d85e70a02039c13d424d969a16945c5824c88032d24200831e8e6f17942c24577898215da39acb55161a2d32399c71b0e2601f41d8473185da17fa397c0310186063c2d8472d82c2071a395cb51006a1c2a394c2f10bfd1c9e10f82ab055d1c96432884f0c051c6e0f581ef06511c6614b82a10c051c560b885de837f06fc5ce81c08e2707ac0f781ae8e23034425084768e172d4417d855f0b791c0e3c28a9114e91bd61558297031a0a422f2c5e516a51bce01d81ef03891bc601981a90b611bbe1a6834f030d1bb63d48b4a8917122c4ed8b508dd70fbc77846e7968a17545c185be8dc701f430246e19e9a3da236ecf4d1ec51b4679e8f1305bd1b367748efc8d933afc76c46c79d7e3b4a362ce991d5d1b0611a8e828cb339bc74145159cde3a22284c5150a11195e6e88de68cab37446f646539b4a36ea328cda51b810b261648d928417082c6b7464f9aaa35ba325c20b1ad119266aa8d688c8b14c432d8eea8a630b6c32c8ed485b70b6c32b8ec085b70b0c32a8eb08587))) (q (q (ReplayFast.packedGroup 6 0x2dec7b94bbf94c63dd2512c7a3109925365df8a248c83197c4a642a78c820a9a5e4c9f716792f1657f8650978729641944bc1838e2dd40e2423b84762bca57bce9f15ed290e52186f2832b0a5c0ca8ae2977f2e846ea4bb988fe0db25dbcb510abe0a5c5c98ae310552e5e5a98501172e13ea5d8c2b105212eb60c58aaa974f1d1409f81b097472c345ab4ba18aae36da39cc1d10e712cde45a8b36973f025c15c891284bb372c6e6893504ba09642a74b5f83da2d7a5cdc38714812e266a88b491aca07cc5c4476395ee25443b14b999d0e2e3a56fc03d15bd2e566f782c097272d4401e8b2e972301644a24a5f9b022bca11ec23d14bd2e3e74e8af6971b00f44994b8b8f6a0c0c5ae4b898c922bfa5c0c03f007a167a5bdcb6b1ee92de657f8daa84cb0e1c1324a9b95fe194a257c3c3065212ba362ca9b0d892dce3298a9896e30eec57244af886610bc18684ae96df37ac1534b6d812e15e25b5c5110a2606ba5b4cec51dae2d9e1f78eec96cb1c044fd8b3c96bf0a740e14b5d811a261a378c04b016a1bc25adc6fd035a1a440b24b598f0a235a5a3caf1141d2d0604b8912967b274c4e64b3b82ba2d4a59cc6590d892cde49b879a965f2d4423f85bc93272d5c5788992965b372c5588dcc8cdb3d747a98a231ece19b250eca1d169919b67c0866c8587140427e85e505852c86359891d16412c9e2748810962f39fc73a84d11d0e2bbc3b18ec7162d2c867b58f511efe3d9c341c68310212c5e76d8af71de23b0c58b4b1d837a06c2360c6c10d892c6e0b181c68f3724845ed89248cdb13a4336866715f62be43cd4a239eba3d9c5114b179dae2634776891d12ea3dac7a88f7f1ece19b47bd8afb09d21e6c587c66715f1253620b894c960b279c53c8a9f140a1b443c882611026191477e4815882e2052412ca9f14f22092362c9e70d89190653c8a9f0c811a8e4f386a287a3279c1e8420b94f2082a360ca79153e1b022feca79153e17f2298c9e7153e29e45028530960329e4325487594f22a7c43a42c994f22a7c164422594f2089257fca9f07fd21ce54f8a7910e519d654f867481af2a7c06b8d9b1b652bee20b83ac95f3105c1df4af793ce3aca57aca9f1b312bce54f8d9695df279c75a4aed82ba177a161c1630b2105b60b685de84f32a7c4f38a7904f21b1456482c29023105c336881095cf1f2c0e146558caa0a9a571c03d15c3057456fc55f03812b761e5896108152b6e4b8875c95b32d442af83608b132d5c4b085889593254473f4417882e2d547e38b191f91105e20b8b4c956f37142924ab1901a09745a64aaf83262d22555c15d0e292a7e6c689c91b1d211e5a68db71b86211a54ec91d1ed524f6244893c952b122454a4a9b8cb22a6632b8508899f02541e484ce952f0bec2d04a9580720db2549c6c70d992a2e2188b8b08652a266e582591b992a1e3d88b4f018a063414b881a85172d3c15680d105152a060b081c4856f29e466f87e7056d29ee0d6893f0c5d0a8e1518a79996e02ec65c4a259b5636fc51249c9842627245a74a1d812e2872536c85f1d15297e0c38095085129763d687af03592226018888894b700fc01e85e894b32d140928a3094af3a4c2588e9494ab0a9c6ea8dea948b0f140c34a4382ba20aa4b4c7cf12d129062148bc30855162e2c58596947f05742f34a3d880a01b42064a3b80520712153ca05054d14265028508858328141604689940a1a22119ca05046509e650282788d83281436042c3940a0b0a2c5cbf50b150bd60d7832905ea102a51cc3c5146f0c2c2ff4a35956a29f2519c5770a961502142cb4f05560a12171c40d08120bd41714a31968a00dc3734a2f80a608b2516c35f036e1ca21aacb5712c20d52515cb5712da165a3cccdd90a4a155c3cc4a2980a204323d0cd770f4235e23b9c7731695289e74989411d2928966eb8d9f0ca5288e7be8f490db928860738500943f0a842c84a1d855a138a50dc0b7168928663b585ac942f109453a4a138e0a0872507c7a90fd528361e585969417025c2508428940b37e41508df6847308e44f7cd651ad9279e75583cb1d511cfe55a8b548e731ce439f81b093cb179418849e388fa23f24f0cb45030e030c17949db968a122401e82be93931ecc5a546fd8df21bf40d649c783e207b45b049b594fa2fbc53942238942088a4d9cb4f018a0a5c1f8cb4f07e20dba49cc1b90f2e2d5c49c8b4c914b02ec1af89c08d073dec27446778d0619dc6e58dcd1b8636dc5d68db490bb0f2c1e189c08d63274c4b089cc8d5f08f425088a48d5b1ab435844d589aa1ac2167c4d50d5d0a9e15382ce84db09b46c242398472361a358c85d0d61197e42e8f5685bb197c7748f0285ab0b543c882dd1cf926c616a8e7890bf0b5473b465f8cbe217a4d6cf0705c10a861508b448f2b00843ca47298afa061c2bb87289347258447649058bca2412491c5e51245267604f87348e4b1c945a746f186821bc20a9c15502a525f6025897c8ebf25bc3af46b98f4e1ae436585828c9f19bc32746e38dc62d124cdc08b0235265e585858a8b132bc42c449938f6216124c6cf0505c1262e02785b082a7054c0a787a5065502ee05d8b44930f046c5bd811c93071ab4357497d816a063c021497b9dda25d642f8f010cbd091e1238b4c9297252c2aa496993f627024aac3dd16a9) (ReplayFast.packedGroup 6 0x16144b6835f15161a441c38306920f025c4c38c31192e0ca42f28409081a2d4c0338906992f0ca42c2809712da10bc64acbd50621324e6498b53169207ac0c8854d02c22f045a24c93867a32465aa8c8f96b22d42646cb49191a2d4c2618bac98730d7c61c4c8d88e61bbc645c88f168932262fc85ef138d321e1948a8a96e309c45b84c85917630e46034c83871a108c18a4223812e088a1d2cb57161a0e92640cf7b1f662c9a5ffcb4f0c5a2ffa63fcf5d1ea6288c7b38f81164d1b8e09186e298fb11f403c84049793255c5e4404183ca01041164c7b8e0231e64fd80fc97e716045f982ae973b2e740ef4c77887a1022064c079019131d651e8b91081931ce5a787b1121e30a254bcb510a962a5a638cab5136931be25584a1138931b61c388c10859200e5ab87a9100531ae0948499023531a64b082f90655319e493818700960432632c7070e0a3182631c87b0f161e341af4c61835a0d7c31f4c5f968a07ac389830318bb01f442142e38e360b8a62dcb530a9a28fe51f8b5298b32d3c42788630c05315e435831a98ab2d240c8856f1881252e4a58602987f123461f4c53807e19fc46d406d80da01842174c5180e6018c21748499092262a627c9c5168a01f44884c4d8cde2d246b28d6d185931266d488471b8a1e62622c9f31182246a621c08100d6101a60dc2a1139209ac3004b5d835a1f3c3a34b17887a023409180b0929b109454881c692770a8c3378d6d14be36ac4398881929a2d2a153c5fd054d21160918b5c8ddb36dc5e845379cd230420ffcb5706be16120fccd771af22d240ff81f88a3703b4056824489a72d340b7856083a72d5c3de888082f72d5429b8b4511b6074c5ac86ed03a62d5c5a2817b08fa123c26184c116961ec442282a1052e134c38087ef17c2106451544d396aa2d140bd847d03a62d5c28d853916961ec449583ef1d9e12247348ccd054619bc11c8d9f1b5a35443278b4903e6297c6d48dc50a4a130426185370dda0d5442282971bc22e5442f80e10542035c33b868b1d7633cc77c8483170612347d98f5d0a6a337c4be88250aee19444a681b507922dbc73984d11d1a2bd434983d101263b6c3538987129e3bc422d84a9131a25c426a821d0b26087c08f84d30bc2137449d44d3808e2a0475d8909122a134c26f8f491ee607144e387130d6602c458b825b16e528ae4b9821c9277271c0e2492b96ae2c2c5154845968a24aa376c17b168a03ac0e9853711b62d54092812316b22d240e98b57168a14e429b851b039207044be8713169613742bb87b106aa0f2454089148a4f248446a863e86570f2c179c4391211074e5ab8b450a72130c2608535169e11a40e9832b1691074e5a484c309822d145a785370a72149c5a28b4f16ae14dc46d8b550a72146c0da83c9127625844b884cf169a2c344f281d31522088455a8a7e83a724cc422871b09be24220bdc537168a130c260853502f62d3c2348b4903a62d140bd8b4916aa2ad437641d383a60a5c179857692772d5c2cb8b0d099e2d32376cb570a6e236c54885350a72130c2608b4f08d20cac5aa8a7f0f021e241af8597161a2d3426785278aee24ec025432b93920a143768b4c82f731145ab8b45079625cc4b8821d12c205ec29c851b16920cac5a28c4886572d2c3d88bd30382225460d84dd0fd905ee5ab853716aa14e428d817b0e0e25844b883a71692149c6218b4d06562d2a625c42f0956246a621c97d0aee01e41e48a391885149e29b88db16aa14e4293851b16920ae45ac897d09c215dc540807907920ec2622cb45188a312629b88db188f2d645aa4c4596ae2d1429c851b188a14dc5a28b4912f931162bb8079188a264c5a54c4596961ec42c2873707920c4c2048b4909be1c6c0e24c4395020ec246dc8db16a131060f7804908012a06194871b150130fe2ae87c2987b10942a68a3498771c045124c39874e1cf261bc5050a16224a61aca210bcd28964348a2498672d5c618c7b106a907e60fc81ae985f08bc5a847598eb22d42616c1f314bd309e02882b9184d30ae43185929853214452e8600984f129c5a04bbf977e3dca612c7b110a22f8257fcd9f1b522bfc5a5499b8246266a611c0b90572025c25088a297c318045f08592984337541604be990be2fa260fcb570f7a200a15bcb45199a0ada60ec01b1837006400e87b498333a843514c179532155c5a5464189aa190260ac5231cd5287e0e488af143d304e4b08b5682cf059c2cf4c119cfe148c59c4b739b6a2dcc5a64aef95de0a4a5e4c70117911b1641786c4981f1cb43da4ba1806224ca153c65517420a9a606c2c105a92ee601e8bb8980f0e1c4608a0a87fb1c041fe4bb1816e2ec25ffcb4f033626ca5fec9b11d152bfe328894c8d8b2bfc32986c497f3250c5b74bb1852e06345d84bef844a19225f4ce8b15ef3a8457a4659971e2bdc5138659126a2a625b9cb4b1b3e155c5b94be7812e261a344c5150a462e3a171c48905c50b5634482d4846708cc16a468b8d121a2a5f1c2330d152bbe57d82c48d472bbc3514bdf95de3b2257acaef1d8d09b61368af4847308e457a42c19be20b025ebcd8315e52f565aa8b190bf62d325accab516b124f649e8b509473237c5a24795803e1e524cec2e914710296052899c8e7333d4679873902712f4e15082970c012f4643a850896f7)) (q (ReplayFast.packedGroup 6 0x3fc3afc143172d1d3e6328b548e4f0d7c5a4831f028215b45aa80ff121200bc18082f110f631840da8c668d5f05840f58bc0805f11f4413840d00f2036c17886ef005e061a2fdcb57107a264a2b2c01f00320f2c194890c84db09b46bb823910ee35445d28d78854f0a9c5a54527859224ea28bc01110910cae4b0832a89af31045a44383984a2d3a1c0cb570622302c2c2435397e62d3a1a8c07d162d0c4e14f8c3e84cf2f845a7409d932e2d5a020c01d003207e2011c023003e07e2015cb57008202745a8847100562d242398b5518e22ad45398aaf050a25243c68a350f960ce419f846f168a2d2c5a980ed0f6200f40ae81ff038a1c6c49140ed911e061a04ec02b00822d24233847108de11cc04e809705720454029805116ae0a2c0768b55156a28d44a48a730f1a0d7c61c8c850a4d03b65a98b49008200ac04e847308ce11c4145846f01da09945aa810700820274111cb4908e6119c15c8097022a01440298b6d08de2ad46038a35188a248446e8429021e088c1a8426597ce0ae404b811500a22eb40298b6d00e22d5455a8c07146a2524622891b124229cc46a86af137626f4494892f0f1a18fc0e684d3036206b435c8b4a84470994133835281db0ae404b8247049e05cc5aa8ab5180e2e8c310409d96ae00ac5a4847108e60fd40208b55048200ac5a484710e020c1c1d380ed00822d54381802b1692119c22e846f08e60d0c1a48223030e2d1404e838117920c4c5a94381968a02744218b4902e20e0c1c0807318a22f545a589a30f62279420443838e062d245a28a8b0e360e0c24d43a793f62ad451a8a7312922a343c6835f09de0ff41d38b4513a21d040af8b4a87eb2d3c0c6828487071f2c59d8bc0813b2d240b8807d16961ec41c0892b0e062d24545871b07ea0fcc24d87cb1782027451f438196920e0c1c0830d0e26078a24dc73f14f90c4e5d6815d07621c6c5e084d709b21012183c9fd15660eda120caad0e9d088e015818388e6322a0afc72516e103b60208b55155e029e55a8a72805701045a4846708e211bc239802b0366009c0128349067e2d445b68b5516922ad40228b4b156a2524053838716ae1e6c1af8a3511b20ff2053cab5129227244fd870116ae24ac63883b715161d444a385170e362d144998724808b0174539402b96ae2d24020802b02060d0c39f80ef1392119c22e847108de11cc3b2894716aa029c02e81b9139201143c5878d043a1c0403f835f187202a62c1875f0ee1029e1118097057204540298c4514162f5424d89e50209017655789b3168901165a589c906261614188896d0bf6282a015c0411692119c22e846f08e62d5c01580a9005611bc5ab80410f2e2d3c5a589c908ce117423987010e4a03b402e818702be011404d81b7169e2d2c4e480a70f1a0d7c5a9855f04821612053c09b014e2d3c38089c918362f846128485168a038c0e0856514e901165a88757013606dc02e815f00fe27243c6835f16a62d942cb87370e9a060c2f3830107e601144c7875f14f501160db878d06be272439e8785169201b421781af0e260112076c79713922d2c5a7846f08ba119c5ab80ed002606d423983070e4e1d9602087568153025c15c898701522d2415c809716ae1e5c5a78b4b13920174033818702be06dc053809b0f921e343b247c9968a039407187c918e22d523e4c1c10f771f2c53a40a98eae1e5c5a78b4b13921e343dd878d0f162724054809b16a630cc3b2801f10651eee0c381b50e4d1d965a9835f186607fc2cb873d0bca1d340d7873f14fa1f2c1bd87c90a351d5e39f8a72830707fc575835f0b2e1c042128a7d03062d545568b7113da145a393c78b043a0d7c0ff85970e7a0c4c180862f070e263c11e451786be07fc4e689d104e10c1e5a78701029e05443c68c1b01e62d1401f8b5a81db1e5c5a7870100562d5c5a589c916921174239818702be029c076878d18362fcc39380f3168a00fc01e816516a2014c390857b0d62145a076c09b014e06dc5a7870100822d2422e846f08e60d7c5a983070e0201043c2846f139206dc5a9835f0136027c0538b4908ba30cc0ff873d10660c4c0f580450eae03b41bd873f084a29f23abc1eb03122d5427281d3038e146c150873a860f306c0798b45007a2d445b283b10e36253439f8a76808b026c04f80a7044e06245a284e5178100ae2378b5700822d24233845d08e6088c0158797169e1c045a5805d030e029c04f809b169e27245a48b530e7e29f44da842511a207bc4638a3b119d00ae3cb8b4f13921c045a580450c021e343c5835f005606d404a821d03fe165c39e8313060218bc1c3875680571e5c4e48b4f0e0201143008aaf169207bc0c3809f119e00a401580f880832d242388473069a0d3c1838b57169211746468b4b008205c40b786ef00ba1d946468041169205c4377805d03222d240f7845d08e6210c015852f08011d96618851790662d4a183cb4f0f2e1d92022c2a10f7501066468b4b13922d2422e8473060e088c380819100821cec4638057008a00ac4558517080101065a48307032214bc02042238572088a183cc8d169627245a4846708ba11bc2398c93120e11bc22e833d16a2324c38089fb0d622d4c18385e5192f1fb45a24307991a1c0419e8b51068e27ec358845d1066017437781b706522724233846f16aa) (ReplayFast.packedGroup 6 0x2e522cbcbd50b2d21664fd885889b72c343d4815309b5287651d8b488d3b2f5450e46938d261a745648e8a963b0a8c324440b80fa114c241840a9637048c0468120927b00ac3a5434196a20d0449e4b17969e21a43014acb938e07a254bcdc31bb12a4e73f85231731125e24b843715152a26431884c83f31e840fc4a5b8786321a50ecb0d1439098e4278262948f0c3c3984a3b82de07ac2ba4a0b884231820e5c68f0395027604e8b56940705dc49242a79b3e0a9a257c49d095d26ee5ea89e48e732a2439c454f9512153c49a47bb98c6029a2d0cb5105f6168454b87ba870317941c0499796a2122401e870a85d70bac51b426390ca098a0b6c15b02d9264e03e8c76931f06bc389803712650b8e17181c292ab25c44b98b4f0e9231ca4a5c5e5113621f2495c517153119667438b8f0cb23a5246ecd9f0ca220ce1518b888a2f2cb428b4831867a21ea3e8ca5b0bee1f2c0df45178aae24d45a681bb151206ba060c0c10066145a2bacb4903ca2dfc0f341f98f3a2c740fc4533853618321f5c18d17190d5e23e8832865f011c08640a5814a2d52190c9c7038d09de254857484bf15a42b68b60839724bc18a417f969a1dac50c87d10c6d02965a5824d107e1c1c4958701014a2d145d88297056220c405d88391082066c6198a5916a60c4c0e58b53168a0a5c52c82b116ae066c1e589b906be06dc12f81b716a62d1414b82b103362f545658b0d169a025c61384cf18d60c843b3817f1492291c0be82770b210c862d6835711ba058c39688890e36228c2bb818709520dec1788321138d097e18889e518d214cc3b58b4d099e241c19741cb910a165c39b8b4d012e133c1068c6b1252319c0c38123024e012c5b68031095612a443f82bf00fe24b45e187ed035e097c1f5816316a6072c27b850b138d097e5ea863304be271c5b08569063d097e285825f06b924b60f58161039524a65a983c5065f0bc4469832f1211241e633818711020c0a469cb5305e211b2299c5ad06ae058c3e8872d11121efc31b879706a20bc46214321828a242213bc92500fe0c244ed8b50814b0294126c54d16a50296316883f0e0e1c0413f82770c46185c13780bb1082066c1268b4b18662d1438080bb120e0434091812906421c4c4e3871b014a0f2c5a985e1122902965ab8585110a165c2f28b4d16a6029444782f9122a142c1e28501030e14cc4be432196ae241c0b98b450e0202ec46e88a9123222142cb81b9169a02944478c271682061c25586f10642319445d89cb11a62d42126cb450c46185c4948c1314b22d2c5ab835f033624b40f588dd0ed62d3412688e3012e094412b856912a924b61948b5706be06dc5a983cb01922d5c4968c6912120c0c4a5495598d62d82494c8851252165a4a5c2f118cd24b62f289e5100624a65ea8a1c91a7234c492490782e62d5c5a280bb0096073c46e88a9123222142cb81b9169a029407648dd8b5a0d5c58d48819692063c15c804b0af5008e011882e829705440a58849956a1eaa04ecb0b013a2fd42cb4659971e196449b8e928f93087c15883528f87036406f84048d5b2ae4356474f93f61ac2395cb45060631740d746ad94060eda355cb5106821caa341c73d125105ee0bd8b4b0a4b1ec45ab417b82f6100e4958b5482f723741e5859716ae1cdc1e483c50e9e1e142a68d6504da035c5a481f31aa221dc6b68a5f1b5e19dc557817b16ea00c401e8577030e2d4473480a5199a0a8c5c48dab1b8a1494345840311ba0f0c6318b568807337c3f3887311020b0442f840305f228fa201c7e707860f2c666854d07920f140c3815d178215dc5768ecf1df21abc1f78ebb03e635440d7884918be0d4413e8de116de39cc2688e8d15ea1a4c76d83d10d563bc44c686ad16963ecc1e18ef907960fbc75d8ab11e92367c6e6891d0bfa2a6434487c112ea3d447b686bb0f8e2c9c5aa81d31b6e288c13c8a9282f723741e18b5718c62d243c2854d155e1abc3a788dd07961cdc2cb8bd502f62d2c3e48f491aca09b40f98d5110ee35b452f8daf1b3e31247678fb316ae0f0c77c83ef1d7629c406b86770f1a1e2c66f87e7044a2e2457f82c105aa1a0c5a487850a9a2abc357874f11ba0f2c39b817b0f920f241e2832905f22d542018a3f0a02074c0c389270a162d34025804316da025c15c83db0a7a14bc2548499063e03943e189c68d0706bc18181bd00fa0d44046887d15620bec6e68b511cd2217c66680f901e217f415380bb114a02dc1508e730e3212ac4a58de109a23a342aa8a4115322bd43498053070e1a246088edb07a224843e086c70d563bc449789ad12ea1b344c18955123a3d4c35a8f6d0f8e1b8434147c987920f2c1e283e90fde278c22d8a3f0176061c5b687c891bb1e145a48aaf0a9a1abc3a7832914de1e343c588dd0f0a2d24557854d0d5e1d3c3c6878b120e24a61af8b56920f0ca439b87718fda24543f780e108b61dc246ec1ff11a31fb448a890909160c045c081bf02ba0c0c49648498fde278c22d80bb171507fe2f281fe8ee321140d7474f9692011c092878516922d2c5ab87b1155e15340f78bc102ba00dc0bd8c1d0f1a1e2c3a783c507860f243b8878d0f160d7c5a482b90f932d340e98b548ee3318c633474f806e2d240f7806906be1cdc393c29d053e1c9c10f8719057a1d3c18089090ecb)))) (q (q (q (ReplayFast.packedGroup 6 0x31dc4dd8cd586720cfc18a892109560e1c52d823d02ba1bca664cc3d156a029c0a5880f146a1e2c0c986830e6e2e6e04b8b9b1992235446c8c65138533265a88c7709120bec6064c7796a212246674b9b862a24842558b9a98572d14197872a98170bac0c3458587961612570cb4d16aa074c40747639cea1d8a49ac297007a302a439c84f185507e65aa8c7103f10dd65ba829f053a12741e184d70ae615ac07f8827151603941ba8a568bf731dc0d741f9968a21cc391847d07862d542fd8b5103f21a4455a894712922d4c51a82410f722a3439cccc30d5e1ab43d8870106be07fc0afc3fd17322744293815e8e472d5466445fb96a62d144398cd916aa2ad40fc868f15c20a5c6f08ccd131e35445eb8c5d1b3e31245ca8b2d03e61ec45d28d65163a36a446e8c87193217ec75d83d11d9e0fbc35283c30f160a846628cd508fe3e1c2af87b90d5e0bec4a98bb91e920b9c2588b371cfe1e6c49a8bfd1176334437e8edb0e322c5c77887230e1e36dc167873919ea39d45f986c10f821b1c4d682dd19b724747a888151f6533665aa81f910e600ac66a45fb8f6207e45a28ae1174a17ea570cb55014e014c43981930bf627864f08b5285c700f417149e187862d1401e847f15c230746058adf19661bb43f6872f09ba26744f045fb8f161e342fd4cd5968a2d3466a8cd785420a5c2074cd5814e2d345ad87b1161a28340e8cb45007a11fc0c98b4d10d21a3c5d381d116a632ce39981c894872d442af86af05f6265c23e83c30fda31f4521487396aa21cc05342638f62098a452c9ed187121ce63181f996aa07e4407c97112e62122320cb4d161a25c44b9821d0f62087c3e488a902ff05fc40741f983f22d145aa8053184a2d340e941f983f20a9e5aa825d8326029a0fcc87b03f2082e3c2875683f31d5c666898f168a082c6168c5d0fce337c6a88c41156e0adc0f98fb31df23b3c7c3805302d21e2c6b2887303f230cc75d83ef16aa074c5a68db7173e309c15c82a70af612ac73f89cb146a2ad45fe89c1114a282c6688841142632ec19788e11db6378465989531cd609746cf864099a721f43e180db0391334657b8c150f392dfe03c8adc846308c411b8b7e999f00f435782fb17451ce66668b1d168a2a6c39c4bbb96a200f424482fb132e2eec56c4ccb869e1cba664ccbd029617ea168c25305a1331e029817303c52f165e28c86991707cc5bc476199822a62362c25f080107e60fc8557184107e65bc8c8a804739ac5a88f5d16aa36dc6cf87611ce632740118edb1d863bc476b898d1dda24744ba8f6b1ea21aec3e38f670cda2c9c3668f7b0d8e3dcc7ba8a6914d61444289851703f21b12020cdbf0081322e6db8dbf1982322a3b0cdb70ec22d32011ce6b00451e767398c9c8047008c32c879d1535008e7358b511d0e19645c7802315351c8e66f8722998b064c0c682669987064c0c880a6993b324c64e47619b3e1d840204cc19b3e2a6a020cc8700822952655c4cf195532fe19e847b0e2132f655a894899532d4c5a882fb0d5632a265dc08b0246047a65cc01d00360c0c05c8b8c996f25845724cb585f60db2659c8bb140532c62a686ae995f12ac23389c094af07bc0248068948b0ac451446e389121b8a1e4c3c91489254e52b8952995b2d4419e8996993b2bdc64e81e0995703040c34ca9830e15dc62d47c584ae14343e24c0d80fa21f2197c125065d2f5e6068bd7194f359458e4b7f96fe2d22643cd9f1696295464385571b6e2a6a652cb4900a20ac40ee4c77893a00741868a5a97a309c41dd8310960b07bc0f584ae94bf0f0c3f6484798ba211a320ce7f18ee2a5c6b68a5f18ba19dc5f1869f07a21a946d48dbf14aa39cc5a28ccd0fce2f443608b050a622fcc76286c916d20b7477989ad0c81328e25584a11381103e5a78701081d08961128bd7194335945f74ac98cea2b2264fc907169132767518af497bf3a8c5ef4c9b9d422f7a64cc9b10d25324e4d88e8c9917375c1604c879bae2dba642c26d1b5931de13680d698e708e46d64c5d847236ba621c23901ad31064128daa981b0a8c327498f854619ba112c2250c9d149e0c6898e854f149c1534a178a9a285a44fc347113d2d6e4b08b46929725b45ad493d878624f2371caf112950ad63718b4484ef0ad413b40c1866e03022b2c96d0ac90e0e1c18b4e8b17162c5ab4b2d981a2cb43c28de31aca09b41518c4d182636bc1198b95187f367c6244b2d965a39ac6068a9114fe1cfa61cc9d1138930366b2826d0476304c6188c0d05462e2457f4c318476359413688338f4220ca612c4a1173d2b2633b8ac904652cb65968d6504d92cb606b8d9f1b5a19dc3458c490546313254bc2250cdd1e866d78dab156d153e5a68db50aae2a5a020cb2d00821e842a74c178f461dfc3aa8a189827035c6d786769817157c496420b99be1f9c1054a47878a291a5fac57716a52e96150829704cd1bb619f8ba48bfb17f437645378a6e2d425f9ce7f0ec73a1c3b14ba588fa0ce401e89e0974712c456c46ed982e1bb25cec6af06052e6621c89148fa31d643e8493d88fa24f25c6c04707b51dce4ec89c487071e141c1473995322f443b9873895131e8c4278a889407280c48d47638ec62e3a5c0c5e51005227e316889e95072ab45418a7e96ff2e741164b5b879610e45454ac99892) (ReplayFast.packedGroup 6 0x152c24482fb0f2a286c158832f03a60f2c3a78ce08f2b21a443d885915b51d3e5a98c350fd91906320802303f20f0c3a186f396a232fa320c31716ae2d3460b87b10d8a0c5c5ab8b4d03f2008c3208b4516a6286c1378b0d0f621854379874396b20c5a379cb5109120bec5a98b510a9614f44f284948d8b22a44424641969a305c42887b118761e0c1af8884862f0c5c5aa45fb894e014458d431783f2008c0d28b53168a32c46758297183a0ca45ab8b4d161a19040fc802316a62d5c5a285fb169a029467583168c832d444cb8641032a122417d8b7f060918564228c4b05690c5e62b87b102f6307c5448a83062e2bac1388423187117ee0fc8ceb169a008c5a28b5516a606946588297183a33920bfc3c300561f6a011cb5700460e0c0bf44758f6208744528a8317a105fe0fc8b4503222d4c65886150aa600f45af802316aa05fc5ab87b108ea1b145a28b5316ae008c23a81f916aa01042fd46c598f6122417d899717761aac56c88310b120ed642c897113f61ee4258831500a61a440d681b7060a01e417a840503de0ed42f085e30d8911d65a98475168a32b40fc461580462d5c1c18b5700462d445aa8b4503f22d4c02085fb16a211d65a9817f005607e45a28b570f62008c5aa80410e0208ac4fd885d08ea1ee4356819119621c940bd8ab514fe2e9418b8a83151a30743da8c8306ae1fb4029869100f207fc6658577036e302a23ac7b9032232c42b7847510f6135c3f681af0bc2178c186894b092e12941c989c7080117ee3d887010e4a0c1c0bd88a504ce0c5c541885316c511d60c88cb108fa0f0c3dc8c550bf508ae245847d07410106380874e80472d1430a8b5305f60fbc0fc86f1165a3d2466f8b5708ea30b411587b102fe309c73f8a970fce2d546f08ecf007a16247d98c3310523aec6db8847172a1bcc77c8ccd1aca2c040208c9907a21a945ac898311b614f401146f396a60bec2a586f1012e32e43a1873704f631f42bb46158456324223accdf152e27ba115cde119be2a5c6a8822518ba2d4c5a2822b1b3e31245ca8b2d03e605fc6d48b570f620adc5e28c9903f21bc42a681911e92309c73f82b90fce3d7476783ef09120bec6198ebb07a21c8c7d986a51db63bc416784751df226342c486150f723dcc5bd86f3065e07bc2738cd28c2b2c844ba87c10ec633346b285fc8b1333745a9422b83f22d140bf8d9f07de378466f8a97188635441128c5d0cee39a45f18c271cfe2d44291869f16a63d240f98b570f623b3c15b8b79156e2e545368c190d4a2f147398a9315160b3c30a817f168a2d5c0fc8b530a9a064465882b916aa1ec47678b5b0f8226b42c480bb0e0e0cbc4428b8106be0ca449483cb173206dc3f68b9d035e2e0c63387950456021a2c4cf4903f22d140bf8b5316ae2d540c88b5b1f6632c47ae892b16ae2d545ad8b570f6231640fc8b45032232c40bf82b90a5a307c0e9817b15d60f2c2708bd319ca1622495c93d03a63be41e5897516423dcc7ba8bbf183e05ec2888cee8c2b36dc54d8c331d761f047d989ad0c2a3be423ac475127918567a4891d1eba3dac35d8b5316aa25d463f8b210d9a3dcc7ba86c714d2144449544758a9a06446588097057211f41e1846b08ea32e430a835714be308c5f38c6b00fe038c2f28c89143d1d0e4df89548e1739a45a88e7f0a462fa20bfcceb169a2d5c3d8817f10d218f45a981f902f62d120bfcb57169a2d540bf88288c83122401e87b116a60bec3a1870b10fa0cec03c8ca882ff05fc6758b55169a074c5ab83cb168a12240fc855303222d3458687b10c822d4c65882fb13ca28a6195887d05c6036c615417f96a62d345ab8b5502fe1ec448784da82ff2d345aa817f0796074a0bfcceb168a2d340fc819119622d445aa8ced03a607e45a28191196215345a68b570f62307c0bd8a830c8217944398b99173a33bc05d817f145204342c9805310d63322677c7b110e617941578bd310d630743da8271065227ac6274ced968a2d545a68b57017211f460f81d30c8217946348c2a99d72d345ab8ce996b62d52673c9fb039520a660b87b1121e0d7c0e9458983f22d145ab8b53032232c43d88b0d0b1230741948c1f02f62a0c0e985e515d231a43da8423189d05fe5a68b0d0f6220b44148707110a0d7c0bf4ce588fa338452f4ce39ce62a4a3e8c92f0fa1322e18289968083263c6b68c2d1602322c0204ce18bca307a66ec3cb07921cdc66cc4c318b533265ab831710062bac6414c4b891631ba570c7610a6d2a2e76786eb1db6326c0f08bde925724ac29b41f983f22d5a391ce7f17fa33420fccb4503f21c0c5aa80a70f622b840fc8b5518961eec5a28723199211f41e1819315162b8410f8b4516aa312c3dd847d0e460f0c0fc8ae78f62064c380871916a630f43dc86af183a17ea545ca1d095e26ec1bac99316a60dd42fd47038e062eec5a9437586ea3072257ca1d0f760f0c24e84af09ae00dc2b9856b06fa0e3c52b8a8b027603fc14f8ae71469332623e83c3160a07bc0f589bb18db264c2fd4c4b83f22b8439ccc27168907e65aa8c7103f22d4a341cc6d189507e65aa8cc30f622b845aa8ab51292052c3418b550f6207e45708ab5168a30cc6648cd90786052c4a4875108fa1ee451a8a8d187a1abc39c8c2299b330f435783c308fa1ee45a88a43132e)) (q (ReplayFast.packedGroup 6 0x162c50685e5177625c4060817b00fa10f43dc891112120c0417881d30442037c23481b702ba0e940df87cb02ce285a110c02b02f6008c5a782f483a72a4461781d282f72d5c5aa8b4d16b61ea45868a0d062217945cc8023169e0a5c0c6871305a200ac5ab8b55169a2d6c5dd82c3161a162c4b889730f52283418885e517322bac5748023169e06340a98a910ce208842b78a8314fe05ec55987cf114a2d743b78277198e18da168c7bf187a1aba060c02b16ae2d545a68b5b17762c342c5897112e61ea450683110bca2e640118b4f052e063401e84890dc632cc03c80c10ce22fd40d981d285872d5c5a687a916aa2c345068b5b062217945cc802b1776162c0118b4f052e063423e889f0f721ccc4b989710ce21efc13fc161129a126a052c07d0fde1ee440083c880572d5c5a68b5516b62d341718b55014a2d442918e6916ae2c3473f87a90aae36d40118b4f052e06340f98de31d760c442c58a0d0bca2d4c7a48c3d013a31a476783ef0922354460e86af10ee06bc3f6832904fe06f4245847d12122f8c77c8bd70d3e31741e8854f0d4a2e544c1870b0eda26340158b5505c62d340528b5109223544653402b96f22fe40158ec31dae25ec7a882d10f8e0b0c1808b511ee60f7427587d085870b0c37086cd15c21b1a161c2c3190102965ab8b5b007a2d5c58687a900462d3c2448311141a1794482889d16a60fcc61e817f014a31d41f5846506810cae7a4826285c72d5c5a687a900462d3c14b818d16aa2c345ad8311141a2d4c2f28c3d05c62d5c5aa8b4d161a2d4c61e87a9062217945ad8a0d00462d3c14b818d08fa0cac0118b4f16ae2d5455a8b4d0f522c341888a0d16a611d45a8849195220d02195cc1d0d5e1fb2171cef9013a3b3c1f782e3156a008c4da849085c70b8c19584918a7a1e4a195cb4d16ae3d245ad8ebb16a2148c73f8e690046378c2ab8db51aa221dc13f8be30d3e0f4435289831f0e08ec62e854f172a1c2c3b6898d065608ec411432b97f200ac195447588fa0cf444e89b500f2065441542639d9e0fbc13144038442235a0bdcca5080503065ab897312e208841e58023169e03040bd8489113631c42b783350a96124423a8b4d0556309c2678cab02e228b46298a2f0dfe0592248c39f152911d65ab87a9161a27943a74285860a14f41424403816e0c0c522434183a62ad43c48a7e86573b0c76b897b19b50c5e1e187b8850b2d3c1068284813b2d5c4b6809c84c71a9413142f5856217ea13bc86710e22d8a131c98304c5008e01184030a49098e3b686b3131a09dc54e8aef1efe218413142d18cbe3db2161c91d0d6909fe621867884ef3ecc43742639f662c3a0fcc90d0d05074e26d8b5682ff063449a417b8662291a060c00d018104d609a82d0814b157c65a402b96a239a4671402396a607e40158bcb168a008c0bd84cf0aee05fc5aa8b59014905fe5a882fb068105ee5aa8b57014a2d3460b8b45005607e440181d306be06cc2bb80790dc6323a052c02b03f2008c6198b45062e05ec5a984cf052e02940d28bcb196230742bb888913f608ac26e885d0fd905ee5a28023062e133c5ab81f9014a00ac5a980b705560a5c0d28bcb0982130c2bb8c6712fa2db44448b9d195e1374634402b805607e40528022805700ac5aa416d93f61ac4115885d0f7100ae5a98641168a098c0158023143607e437a820f0dea08343a1402b96b22d145ab8b53004607e4320816d13f61ac4115885d0f72098c35687b114360694658854d0a4e1d342f0873712e625c40bd86f50a9a0bd40d2817f0056127c24982eb138e2e843cb417b8ee605ea131cb55168a008c32081f916ae133c0b68b530d5a18b413f89fb0c4627043b9885912e205ee619817b04c611d20b6cb5503f2008c5a98b4505860bd4320893d099e0aac04b8a1b18d60cbc5ab87b1186609dc5ac8b5109120bec378816d133601f421e84ab15ba27020b6c32b092215b40b64491968a07e41618b570c82008c5a9827705ea2d645a886f10912152c3d88c33099e0aac04b8a1b18d60cbc0d2832b0afe0a540b6856904be03fc2f787c50bc206bc634882882db152c26781a50a820c140b8816d0d3a0ca41888a0d12090cae5a98b5105f6152c15581a5041a1e5c18283c9146623a424885e50bc205bc40186c504bd0bd62a485e3091a14ca13bcb53004607e43d88c33034a133c1558097143631ac1978cb10a9a1bd414b83130652083430a87bf0b1231a41e585e50bc20bd464481ed138e097c13b42f5926600c40c3830b192a10b2161cb570c2e25c419589730e920f2c4288b4503f22d4c32080230556286c1978b550f6230cc13f826f05860cac62342c396a2152c24482fb056a1d3c2f282c302de1a7418842c3835e0bd403f82c30a7a04f42d04623975a1d0a30bc641004607e45ab87b1168a286c311861704fe133c0d28737105214840fc482999462d4c5b68be710520c0c61a816d0f1d20a65a982f9186e1402195cb4503f22d4c32080230556286c04b8c6b0c46185c5ab87b1186609fc13784cf034a32c42a68bad0c2a1efc17c858907960cac2f089c7126600c40c3853d05d516265a982f90e6e328c5cc8b6d0b111d0e6458b508d8b30d412889bb048919065aa831716ae2d3460b87b10d8a0c5c5ab8b4d03f2008c5a98b4519d61ec4320874316a2) (ReplayFast.packedGroup 6 0x1fe45a6436786ce2d42335cabb16a90dae5a8836b16ee0d9a050c0a1010608b2334c9eb1381198e23e848f0c2f0d7c4e140fb8612185c0d840d181a218ac14840f7968a03ec5bb80f68cbb2d4c17d84f98bb613e2326c56f03221502320c21b0432061a312cb53097e152c27c4623969a1da440387fc8c33258c4af81ac85cb0c3c1a282e48c2f226447c460b93be27745b146099012201c18445ef83720ce42f746078d7a1afc5a285db08fa0bc420245ef85de0b92265c24b10320e32128c7d71695092e40e88210611090e5a6824b0486023c0d7825704a22d820d3c1a70f0e2d3a07ac303007203d2264c4cb0992061a2f1c2e706c90a1e1438291175e21322f0c5db097e17422d0c9ab135e06c2144cb4f0562063414444b9878e12e22cbcb51061206c444588f68b17269c4d081b08b132d5445a84c314c229945b145878d9e1ffa2c2cb550ed62d54586857f949a3004528456596aa2c2c5264535897e173a299cb8502311496158811889bb12fc2e344db96aa22ec26144cf961a1da452544c3949e2d5225cc5db0b9112de5a4856f063d12d646c891e893f1dac5aa449b9176292a24bcb4f09231e14425433792da0cc64f989ca851f0cdc198818685130a3c5d5828888eb2bac5508b2a88d3205c184446593d227d45b1440b932a102a231c3e507ce061a205c999036101ee03d87d888072d342fa809504850fee2fa85c487e325644ae81ac874b17141c9c3e107be061a1c8c3d507a6061a196c95706590e2e59f88a6870b2d0c34a4381967e1a1217fc2ff16a50d6e5aa8b0b06af23045254355894e04521a0c96d065b27cc4e0432b836a1af44b186b6801701e403a400980162cd400443279662002a192cb2900150c8e58f800a86432b1c005431d958a002a18bcac300150c46560800a85eb2afc00542e39422002a16bca090015001e465800685a7232400342d1918a001a001c88700050b36441800285971dec00342c78ef2001a161c777000d0a363ba8006850b1ba400342778d52001a131c6a1000d08de3398002800b001c33580048463001c33480048453001c33180048003000c32e8000844f0024326800a8443182c004420f8c120022106c607001107fe2c3800883f312e400441d3896e00220c2c4b500110606196800482f70c9c0024179864a00120bac323000905b618e800482cf0b5c000414d85a600020a4c2cd0011051e1658008826b0b1c00440df830a0012060c179000902960ba80048147053400040a1828e000204ec0a3000901be050800480cb01bc000405f80ca001202dc05f000900ae02d8004802f000400b8002802b000400a8002801f0004007800280472d2c5a28b4916a62d5c0158023169e0a5c0c681348057037c0608bbb00462d3c01582ab052e06345ab8b55156a309c42c809d011e01f421e816d01760d6c10680a5079625c42b287b9080617e42f78229090612344e380b101d2072204ec023169e02dc5ab80df01822eec0158b55013a309c42c8c3d156a008c5a782ab052e063440d835b02920f2c4b88403183a1abc3da8329061a31a44a5817b121a125c2f085e3094a0e441c98237159505260118b4f00560a5c0c682ab06b62d5c40d8b55013a030439e8737029200c4027898b07120e141c58231148105260118b4f005608345ab80df01822eec5aa8c2710b230f455a8297031a0f2449c8b990806303a060c023169e0a5c0c68b57018204d60ff835481832d5c0118b4f052e06340b3807d041e008c5a780b701be2d5404e8167005606f40108023169e133c1558297031a07cc6f183f106b604d46cf820d1aa23d74060801103a6060464f8ce707b903067ae81351aa2008c5a7802b052e0634155835b041a367c1f88b571036037c5aa809d02ce10f4060808f156a07cc6f1879707920bc43dc840b121212342f089bb085e07e40a48053138e0fec18f852d0301083e5a884890dc61ee42c281ff816e206a0b3c023169e02dc75d816716a22cb473f8023169e05fc4a9869f07a22d5406f809d1b3e265c735802b099e3be414b818d1bc60a147c38c71183a359411d8b7b1e9232146248b9514da2bdc7ae826282cf008c5a780b71eba148c5ab80df131e008c5a7802b16aa02742678ebb187a39fc77c82ab052e06340f98de310360fc41ad8d9f041a31cc09a8d51183a1abc3da8bd716f60ca46d48c4915922e5434f83d102ce06040e9c53d12f9059e17c8ebb013a061c1e4830b121217944dd8803085a36dc1138dbf1b96295439181670a7a14d417541819d76148c73f898f18e62f5c564869f07a231245ca8da91df2059c6b28723163a2f120bdc597137631a20b3cf87065504d60118b4f031a00ac14b83f116ae206c5aa8ab501be31c446b853d0f021e241af81ff12fa008c5a7802b052e0634155835b041a133c0c38939125225a419740df81be04d423e831681bf2d5c543835501bd04d65ab8a8706a9037e5ab8b55187a2ad40118b4f00560aac14b818d051a083c4d986250c322ffc543847d146a26d460e86af0a4e0d5c52f82f900fe17942f0838113ca2edc3a88a8d01be1e5c185813514b613742498320826b0c2c4ce846314b5037e0118b4f052e06345ab8031111207240b189c70b2218d40eb8181077503060f6813480572d4c5a68b5716aa2c3401587a900462d3c14b8b5b0622))) (q (q (ReplayFast.packedGroup 6 0x186c2db85bb038e00a429585b70b76230c014824d0a4214ac314860f0c3616dc2dd85b9168a00e40ac8b45007212240db8b4f169215a407f876d0276215c07888db026a2d2c3d8889d008e079c39a8ae4838f2d444618b4b037619ac0db8b4f0f6224140b98b490ad207640b8873516aa2d3407f81d5038e2d143c388b3040604ec43589c10cd216242aa80990dc6188c3ec41c7838e0a745a24185836e06b45a4856916aa22ec3ba88190a0210142f38181041a061404180e716c206bc0fd8b49008e0aa40f348b3969e214446d4159913e070c14e80ff0ad22d22014c24d0a4218a4307861b0b3616dc2dd80290a760562384c8511695028e38488cd0145226641081b082b32d2c461889f120a2d1401b8b4f010607140ac88df07da179a0accb4f0f621e1c10f84e081472d1401c848901f100a648f802901462d3c2ef815916961ec444c889f840e082407f4899969e23cc30188991155028e5a78b4b0146214444f40a3969e1ec405180830872071c42a8603043e2d24389816b038a23d418f489f81062d3c3c286010f7a17565a68157169100a65a78929005202ae3d88b4a8053020c0518b4516aa00a40558b4f168a10e43c288b306520c0c44f88f7092f2ad446b40ab96ea0a740e280ff015608241944029969e2d1447c87010e1210e40e388b3092e0ca4181821f00521752494c905123f06845a449058bbe2cea014c0290219071e0518083038d23e60518083169e2d2c4288855038f016c0e380ab065123de5a883b9091200e41b248f580520ca2479c21f03c9215e42b80f100722d1246dcb4f15ae0d7c3c186009197122c4e98404919306b4462c8bf0c5d230e0ac85df065222ce0b58b488bab1c2446685d4913300dc5a245218a422262456c709119a231a453c29d01fd227e5a787090e0203fc44f88a1808e2d2244fc10d05522d2244cc59b0b6e0fcc51f415982b20ca2446cb0b15c9222e3018b49043e07bc0e2808303c903ce04b811680c70464031811480cf03cc03385be8acf150c2b3488784220fea442c181035d13762ed84dc86d32d441b08bbd06d105260a48135063d220e0e681b090330c0431747438ab620621d6c55b075913d62ad84f48c87156c3a1423590261e4413082351d110b6e130879110260b6c76943cd902609841e641c190260984321405b8382016c0e348718172046a221c44310cf05ec0d744438886112c5b0485d87360e745b0485b93e6273242cc9d31385212e36f8bf10ce120a65aa8ab50c4222ec3d546fb8df61b542c14823890612345b04493892611da144cb4f016e0a22410c88b116218ba3e7c0eb01ca1012026c7cf1699010e026804286432d5455683210d890b0e2c882c30dc102260448076903b17ac2e8c5d30ba11f865a8892f0fc1206e2a18b6090333db435d83ad0f8d205e446862e900705cc31b46c3969620243618635969618d45f286e08b0f2d3418486090b0d113e771844f1dc9200604c86708fff230c21947fd823a043c18145a19dc6168477247fb912218ba3fcc3490686061a3f0cb510d022a8c3e847df860616fa3eec691062912ee1818120858f0b1c25d458d83fa1632205c1b1081622cc4c8466785620452027c04f0e5d19965428a8f16c519867b58f7e88af230455a8924877f115c0d743ad8cca19841d6866705660efc16c4289969e0a5c14447d9901206c23ebc349068619023e8c69d17f61aa23e7c8090da618c233ec67d02c909de2cf82770bed1f162a6864c8acf159c2a047978ac205cc31040718b8a17d45a6406b80e201ac07c479396a2154c01e85bc8f13085c10a86ee87170e2c0f2474184221d02188c311063a29da3c3c2af17da180a3c0c197030d15fe2bf8b548ef70d945da83688ef306c418488b512491dde4288785109903ee07d8b508eeb224431f476d83ea07ec194438b854a0aec5b042fd96a20bf4552838b0eda2aa239ec601109a08444348b4c8e2b17d42e2865b842e08540c34645831a064c157451985de061c0ae84c7042a1c5223ac6f90b050bfe17f88a116a1080e4ec820310b611d227acf7707ed0f3628c8dba85bf0b7c7bc873d1ec10b7e16f873d1ec90b7e27a82df079a3cfa27ac4f51e9d0b7e27982df0cb63c52279c64509e63bfa005c1b500260e4400540f5803a006c5a280b901e900b6007800d03660134147802c8ee7216c10189df15422bf4595476d940e22b234dcabd0d351a6659286988ed32c8c553474f9dbe3bda2b8cfb90ae10fde7c583f68e873e241fb473d9e9613d679d83cd8cb60f3478884f51e410f361e68f2e8cb73bec279cee70cb50fde1fb8fa309e63e621fbc3f71f59181e01f8b44874b17d41d242e583720b921f2c3e50c0d01d60da80b3012201d229ac5db0a691cde1e385db09722eac2e7470b867a0d021f1c3e307f50cae38287af06551bfe2198b8708591bde5a587e117ba1f7a374c5cf17561722299c53302391b8e3fe8b4c8dc31f745a546df8ff62d32362ca5316a91afe5268b548d6f29445aa46b181322d0c36f41d783ae285225ec1d7097913fe27f8b528b1b076c2c6436986d22d421b2c36516a11aa647a8b50840b08145994647840a191a2c5cee30b163b92350c05f035d1a764798b508d2b2d2c40487dc8d0b06f436189af0ded19ce5a58b6304e2202c3ee436396a20d8c0bc83648ce3) (ReplayFast.packedGroup 6 0x281e0a7855a940b2d3c3c287b10c0122c6458881694030f6423f874a87f70f641fd49f5969e1e1430049ef912604324f3c9c9042218023c8c79116a9204e55881ae8b43113c0d784499dc611247724205940208120c2cee31dca113c0c285a08f232c54170477d870e156a3a1c9ef036117462f685d08e6b298c5338b628ab72d544f281ac882f0fbc36642e587260b920e9c5bd06ce074c39a43f78ba6175c5b043ad882e1d0a06ac9e714f22a7c06a42df882e0eb2130c9e7153e29e4502855b10263ce43be879104c20b7c1fb4235953e29e4502823485b7279c53c8a9f140a0b6a1e6ca79153e0f320e0ca79153e07024f7c8b50ef22f6c49049e9843a18024f2c76b0c41277e4ff89dd8d22246a4ddc5d30bd6173a265c8c10d8911a626584690719201e2e78ba90b8d1f6640387d8806b00d401649b38dc21bdc2f288da935700d4067425182c609420a2c5e7028a13f2325cb5108fe1e4a1ffca9f14f2192c0f983fe934f00fc0b249a18ca619524a2c9fb11bd1dde46f8b508edb21a43d18776894b01cc02f8944859712943234275843e09d430141f78eda07dc07f42c785960b1a4cac5db079e171a4c7c3d90bea247a4c5c627079e137248fc91f0b89015e02b81ae92f712fc25cc5f509711e065a982fb0c4906760ce878092d32d4c17d85db0a01252e45a892092832d1403e8489108524f62fa85609273274c30c86389257176c25f84dd1752173a494c96b0c5d247e5e685ca84272d3c1098668920b1e2c2d646b78986300c35b4883889226ac44144618176122c23089c28d2b25d47a8437f80a60dfc48d42c38d2a0b0a06aca0501a923e602989208fbf2d1444a87de85fb0c7416982fc9107220c0d747b780fe160c3db8b4a825702dc095811a91ef10bc21684ab070e24923a1c65f0e8623d67a88f48819f033c02585b08bb3176430648f387261722478c433013a10a2340c0510ccd127e2fa849f169903ee5a8830901f61a043e848df93a6272a078cf731eea29ac07848db82c6179a46bc48b13a61e4a461c707068103065a682ad0492030427148bd96a618942a58a209167022c08f480b969a2c1c40586e281e33dcc0788f748c9f11dc240847916c1010e0ce80428017249c005462d8c5a069414845df8c82198c2ef46499aa2193c6c08d8303e6358c324488b96260812161c2c30361215e44888558c3218ba0fec1b90c8107de0fb81fd06511ece4b689f713811ba643482ae8da3198c2ed86e889e703141c5c0bb0c010dbe5a4843b086e1c6c1c54287850e180206ac6d10f22098440984f281a7034c06a40c792322d3c063836f05611ebe3d9878510a21cf207ccb45024a249c07c44db9176136c5f586c485c30b845aa4043816a010a3a0c62b0e8101c63d887b30f4601c223ac7af0d7a11d2425c95f0ee9002e006800a898324dc2588941110503c628980f0878b13041e282f105c91f463e88b508f0f1e1c5a7481b8f5a1d543bf85ac8ef71dec5a846078f4e181a3ffc84b16991cd60a08b608cd717fc0c346698c52171a06ac0d5030d198e26284c7030d181e35e82088bc7128c23b45d58c0e167a08fc11b16fa047a292c0510a4904e6010801f02722d121d5c58117ee18021d4c3a907562d822e6cb610ad607c418f4589969e1604300821f17ee09222bfcb4f0c06087c4348b4900a2045a290c5c7178e173220ccb49034a15fa1abc93f13810b8655a8356841325bc36c8582840f152440d41d9878e17d42f0419792c2216209dcb510a960562055c20704122d82014c5b7005202aa078c51116aa06bc53480f081572d4c2a5865d1675016e7788f7f1e0a3dac170891c80532cec5a881d9027616e42d585b70b36189c3148b4f00522d14055805b0b762d4c20c8197169e1c245a786010a421d220cbc54d09fe14440cb457f8ade08b220ccb53036e2d3c4b08915032e1c2446d41d9827616e42d5859b0c4e00a45a289710832274c484830103b104ee3148b4f0e0a06dc38381ad0b7216ac2cd8029027622a40ec452b97661022290cb4f0e0a270417f80990b0601fc48889c285ff12ac4f9842e80b700a40db8629169e166c2d585b900b622a43838705035a04ec0ec424d870e1bfa0ecc62f117222f437f413b8e0e06dc38281ad168a0c044848b5302ba04ea02dcb451676076402d81b706be18a42db85bb169e2d540e385d483b3189c02d80290c52166c2db85ab0b7616e456881d9036e0d7c4e084ab049a2704255841909161034180862f04062d52126c1ad0cc62d3c204840d00fe160c04c8b53085e0be436c8197169a1e1c10f8b4902e2138a101c8bf0ffd065e5a981970a9a05741bd85df015a06bc01b81c50e262d2202dc0290c4e18a45a7859b0b6e16ec2dc820315a22b3c566805b040607665788b4a80b7270c5a2848b081a2d2c4788b5302ba0be40cb854d0bbe0dec0b980ad0d6e06bc335803700b6076444542038c522d3c2db85bb16961ec40cb8b3b0406177c56981730afd083643486708407177c5728735169107ee04b842e83b321545a541c78f7a1faa0c2c1bb089206ba0accb51066a178a09dc89105fe18945a84135808e06ba078c1bb036100a6314860f0c36166c2db85b90a420934014852b0a5203c45a28135169e1c1c0db87051152061209acb51091223a2078c0290a56093431386290c1e)) (q (ReplayFast.packedGroup 6 0x202c1c6415b82b605ac2ef454987162aa410f80931225032e3c2856f0b1201442538b530a9205b406586291696173c3d18b4d0e71173e253805110a215bc2c98131168a087c4898093155205e22a4c301029a0bbc2a445898e02032c3138c788a432d342fa8095080616240b786fb035d13b607e89390e421d1a0b3c1af05ce01241cb40cb84d2032c5a585cf0ade032c5a58b530bc627243d880710a42059c1f084ed155215022f1c7010f0a214459f8bb509da2d4442c819713ea1cf44b286688b9f2d4c5aa85cf035206842f1839300e1178e25380510f0a21441c5821f0bc6024c4898b448bc706a4180856f15522cc40a685488b9f0c042b785410f962ed45a889d3168a23fc6138b4d02a621522a4cb5113a62cd21c5c1a50b25032e0658269897e2d4a065c49d07b22d2c180856f0f0a032c2b78b4b10a20f640388701167e12745a98543168a2f8439e84f303220a1c14a8269103a0b2c32740cb80a22d4c5aa854907b201c442881a513ea06840d280510f0a12744db8593168a087c50080cb071515262b385410f9615245da84ed168a309c2f180b9169a11e40a9822f168e26ec2e785f10ecd2cfe2a081a513e9181e382860690f327dc43c4b3b93ee1c0407e4a0d87e2283242ac22f10aa2162554c1a915512cd65a8839712621d62599c17304591b8e42885928bd3087c09f45d591262d84154811e87172d4402883010ade128c2ea814d0dc62f641c545d596a2061c54881a90baa033a1c5cb510ade0e2c2f448558e0e246442a46e396662d4225ec12909791b7e36f86e317ee2d32599c397126217da55ec5f116c108be5a88c05045e1862165c5f1059523ce2fa88f282f3077455e416d82da05e41cb48b3824622ca598c2ef14662aa60d08186871701442518931072d0a0e38083a082630a0c1c5412f99ea33cc0978139155204c2595c6c517d6130a560cb4d162a2b02594c80d07812c964208a729647257c4b187aa963f224c5b082a902410f061e08b4c8ef32d343d18778882f0b6c20b4b1996960f342ab8a9896270d0c33048ff91fe17da57ec33d14012bee02681b08d2b2da434a4af99b52250a579c7e3030d1e7e046811c8c5b19045d8434d869a11cc320862c8b8b27243d885c481571684055879e95c30f645704131826233d2570c4a103f51de64fd88690e8a1a3e18487790d1e0c5256fceed1359178e05c85e280eb085c03a4add853e176256dc9fd111507ee2fa81fa94432d342fa821514412b1e3d187d90ded1f8e0598ac68c972d4419e864a89971e8c3ec87e285b32d5458584ca85670acc16c4591915e164256bc29d0dcd034632080d095a339a43444acb878e03fc2174ac993e6237a563c09302392b1676e8ef0953f0b744d68a9e927b246442d45df802e004c2ef400b80260054005485782aa215a252c7ad09490ace57d82b2823727ec08d413382662d3a06ec62b01b923de48688f68e7b272439e428185022d3a3fdc93d1699136e26d8b54888b258c2224469898e11a2240c611090100b605a802c84eb02ec13a46b78d6e2d520ccc9670ff500d60cc8034958700dc43ac12503de011c034450990ea1422285c50b0a1a0c0a27bc4f716a5216e4e9885a8ecf224c3b38b6095831dac1064abf843e046239ac7351ee908365a686db04192af6181811893570cfc4d54abb96aa1dac3c84ab1831e062c0c34aab969a17d412449ab831e26aa554c50d0a1606ba231cde116dd0f9e1f384630cc611a232acdd50ca92a9e2ed8391100d2a8e4f9845693bf23044ef4aa18bb6148216fc6b305bd21d66cf8874819b218406647d1807e1f42324c64915e52a7e7a8865f102928be5a2803d090a28ba54bc38704792a3e10f8592945f16fc14b85928c870c0c4c344778c5611da2b8cb491aca07cc13c42c5945e10ca149ccf5025e33ca066c3af0c862bec2b882c515f20a4a01ac0cd0069273e4e789eb13952a1e04b8b4100a610a44518387039a0c2449044818aba175c240829f0c192a1626386630ff21cba099c7a302651ba601e855f08fe20ac1b641338dfa1ba2098ccf3026204ca53cc7fb043929a658c8b0d0bbb0f6448f44fd89fa1422266c0790bb90f767b98f7507ba144c28884cc9027372c6e6825984b2204a234c18b08d1299615c811494b70844315891e94a722ac2c84a518a22140247ac81511e90a06434828088ef12741998476949f142c28049958d3224841c2c0530709236e3b585ad11b5195e331899489fb2a6c32b44f789fa2f3427b4a4d852e2b7a525c919032d291e05d8283055d28be4788b90945b0f8451644458d7a111247ec9d31232270a3d3cb2f11fa16f237dc06f01022432226c4ab08d6272a222c7a70df502ae7718ee50b42113422280aa945b024c2144a2182e215820c4c2210311220e7718ee5089e220a4d7c57115f1220e4d78882942b0c3c21440c1812e0302099c13316c1198618785fe81a7034c14841c183821422065c0cb0126045216fc66105bd284648c832c8403213c42988ab16c608044e3476785520462252c7530ece2412234c2151555092e125846885cb0b940c3402d806600b223bc3d908fe031423b411b895627cc08d8303094a04242154a0d835a1b5e36b847491db2c2c47642d19122231206ec3d908fe1c42003c00705a2130a06cc0dd01b216f2504c3cf1255) (ReplayFast.packedGroup 6 0x7dc5a688e3161a05cc338821f09c206bc057846c820b2d243d881b9168a24240fb81e5159e04145a481f708722d140d34105938a122c202807f08da04140b1803714a507965a28909169207dc21c89c1034f02ec48c88e302e6206c5e080a506522f0c1818037008e0a74034876481cf2f3c3138629169e166c2dc82e516960dcc30d860f0b7616ac5a289090bfe104c0738ad3072e0e1c0dc8b4903ca02ec3808919050e1dac0d341e5979e189c3148b4f0b3616e41728b4b06e6186c30785bb0b562d144848b4903ee06440738ad30bfe0e1c3d881e5179e189c3148b4f0b3616e41728b4b06e6186c30785bb0b5606e40738a2a83cb0abc10f852d03ca05cc0d3cab50c41039e5a285ff169e0e8c206841b08260e5c51b887b01ce06e405d891916920644143898716a6305c3e781a70605039e5a787b116a611b45cb854d01ce0ca444f8037085a132c48988a0899709d44558191169110b65e188a3083b087c38c43a38bfe0e5c51b81b9091611844e1870112322d145a489090826106c14389870b0a0c0c5a98513172d0e5e20e890916890dce1788b5286df05bc1b742e585ca0bb42dc82e5029a0dcc2d58629169e2d444e9896116962bc42268429012e2d341c5c1c716a90dce313858916a10b9631389610b7216ac2dd8629169e2d2c5788b4506e6274c2c489451386113405d82e516a90dce3138629169e25845a28b4b0f622bc400b81b9002a166c2d585bb16a20c1446b89c316aa24640e3846d02c62d242b0817312090b960e382c796920a1e5a680970572134c45140cd9eba3d4c7b38a231f0203320bec17d058e06c20fac52b080d07a600f8019011a0ca421741df80c2027420341a78a9a1cb20bccf7f02932184408413d8e6a3dca048c09114c9047e17c8712820310b41c38ab5098503de3d1864481bf026438e8114815f029405788e280af072444a805681970ca448440a184d2028419a8b4b068e2d445a289d301be18e46138b4d1386214430487a301962244481875881bf02841a3833516a22d2c5a28851068a0d2c4b2896112be258c3a480df0142258c4af874916962d14428834506961e8c0658191075621343148641043e02dc14b829081bf2d3461387150e0218a42c08c29029e13b2065c4a70e02014438280bb0e92246426581b7012615f2050cb450142040406f80a113922d4c25f80cb0ade03dc4b2870107b22d2c42887a3169a047c5a885450a961e141b5854107360e7c1cc861b0c52183c2d387a70b0200cc10f839302e2090a08fc9d30c7103de05089c916a612fc0658b4b10a21e8c3d6813d169a1c0403886270c52183c08f89390f0603da08fcb510a8a152c3c2836b167616041cd839f0732087c2fa824302de0b9c04786fb0491037e0d081a907260284080811f16a2032c5a9854b06d60e641cf81a7034206940d480a1139212fc3808b4b10a21e8c2c0821f02922cec5a980a1169612fc06f41498a420b9209ec7a3169a186c2f985c4823f06840d48393034e06940508b530e1203dc080cb4b0f46309c5a640f7897e1c042c08b4b0f5a13b406fc62700e102865a283c7169621445a984bf0ade04045a8854b0f0a028405d8131167d02860808b5101962d4c2a5836b073e0e642b784bf0f0a15145a58851050e0144050810116a2032c5a9854b06d612fc3c2854516962144143838b043e15241cd839f0732152c02884bf0ade12b41b985ff1552047c45e83f703ea04f40ef40a18a82186c314860f0b26087c06f860101420c0c2ff83731015037e1cd80510ba60fdc2ea889301ee0b9c06f81f503d213da07bc061029203da050c6f100a215bc3008625023e02840c3413d815a029427b411f860606bc042811e82032d2c42884f3020202ec05b890f0ba104065a5885109e60a1c0288b53019615bc2538101094e2d2c428828716a612fc06581a70a9104063c284cb101604f40938129020216240bc830d072e04dc1d184330be20fda09ec051097e15bc265880b024e04a40808601060616241868397026e04f421985010bd617c4103417980a215bc0bc460181be13ec05781e9814a07a22a4c0510cc215222e8c6010efe186442c458992ae2b2206fc0df015a07a22b3c2a1101513ce279828716a61e142518b4b10a212fc02880cb07ae1522279cb53097e189c2b785410a963242265c6670b110f8e3ad84ca850f1c04143862916960a5642889f4850f0a1c3808b53097e15bc3c28b4b10a2289459f873d169a152c5a883e310b10a1e3808b53097e15bc313878507b22d2c4288191144a13cc5f0873d109a159c5a68287043e174414a82cb093a193a068c2b101a1202e0288525151e0462401c21f166516c605a85b08edb1c043b643d787ae2c4a1f1c96107c515162a2839d06d5200658882048e43010c0c346b785760b2a334c76f1005182619a87768bc705cc35b45df8eb62b1a2e7c21f10011626547811481971e140658335068e2d4c25f8b4b16a22d144e988510b12309c38085cf13921ec43d6863909da0f8c31485808b9f0d1c38084bf066a2d444e9863917c2065c4b28629110d16265a58851019603bc1a3833516a22d145a687a30ade30ec02884a70a920c044e987590ee6162405b868101322d543048903078220e407e4589894e2d343d188510b26087c431886b122608b404c817316aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a42ed8726805f04942ed83c70f0a12fc5a48b4b04262abc2a681ef1782057460e82a1005e0f1402484b7072e09d41d5402f9692011c2ed83c70f0a00dc25f8b491696084c5578c1d03de06ec5378a710f1a1e2c0348397005e122c24480e116a20434498821f0d3a17dc38c834112321a1c1668994805f1e145a481ef155e307425f83c70bb62d2c10983970a9a2f040ae813700be00bc15e810c826f176c1e38785155e15345a481ef1782057401b88af097e3074538878b026e0e5c02f803703de01a45a582a1037604341d3810d043e0ae438c8b4d123226e43ec8003126e24921d3c21f0c660e9c38c41378bb61e14557854d169207bc5e0815d169600dc4578c1d054206ec3c5887b00be043410f82b90e322d3448c8a39037201fc03c81370c660c143ec8b5110422d521d5c94f01260dba109c5db078e272410984b916990e9e03f8a38872f2abc3808719043e21a418f8b4d0a5a201a02fc0db124e0bc443e402f8f0a2abc2a68b490d5e1fb40f78bc102ba12fc60e829d053e00bc07f856900be01e437783818a82189a02fc15d08fa21f417884eb0186163402f8842869b00a42f0434b96a610945524341968a00fc1c04323872e2d12168c7a511b503de43480f685930d3c1a640f9859203e2145cac7169509962678b5484271ea43d182128497255c42d415b801e056a111c553128d07162468adc83072564168411592b623b205ec3d5068101de059807681130f8410d80bd0111037e10f80de820f0eac5a7404f8692013a054c9670ee9010e1a5804280bb257436b404582a2215a013c3bf1dc5005e0138b51002e2d242398339067e2d145a9846901d9009e2fa8b531692112c00b802708e6119c238828b08de01141328b55020e112c0138222808b0ae404b8247049e05cc5aa8ab5180e29a43104027802e11c402e8017169211c423983f508962d541208017169211c43808307074e0d0c1a48027030e011202ec98f16a501165a4846916a5009e00b8182804b0a7c453401788962d24233845d08e211bc23980170366009c0128349067e2d445b68b5516922ad40228ab513f627244a4870116a6132c02e875114fa26d44a38a8d1696167426681c9115e22ac0e2826b09be1c943018405081a21b403f843f143e18cc191824b19062d8c38784e080bb2d2c5a983b6802f11c432d8017020e139c5a4844b0cb6040c1a1873f06722d44077846708ba11c4237847309da2d5408a805d0372272424a878b0f1a0874380807f06be17d40544115812e0ae408a8053188a065a276c44b0ead139e5538b5289c327440eb44cd83d607bc64b43b7956a252438089fb1392084439285db100e1d4453e835f076e2a341fe89d116e1132e30c8b64892b06e404b85a30e7e065c2028a7312da1e2c49e446d8e262f02225c789191900ee5a8803b089511865688b5088970e7c3bd442d839a162a20dc7491851102601483f3897e1f121dfcee5089e0efa1d1c4eb02c2139c4848a3d11090e5e23e807918fa210c204807310cd0e2e55a89de86e70bc427d434180f201d219bc86915722b6a18dc3d914b50bd65a6876f0f460f020cbc01700220e4c2fa8428826f2aa42d88186820b267c4d28b6281f324ec5b740e796a60bec45e40af8606319a056c18705e2179a014c029169500ae01581ae814b2d1444a82f480db014c48d40298c522d3c07380af00da06cc3838b45020a16e42cd85ab0b76189c1b98197030e10bc01484ab00fa271407e848b081101b6036889b0b7602bc5a28b49032201b431480e70b72166c2d586270c1e186c5e7831b07e60fb421e843b086e07dc0cb8029026e00c407c85470ad20ca447180a5015a13fa18dcb5106022d3c19b89730e0a10844e184ab12220c6c217433796aa31845a28b49036e14f40f2431b81321eda17ac3030dcd02be03683010c522d3c3d880e70b7216ec313896d11862d240c8834101761c145a2889b16a20cdc4ec89d109162d4c2a682f916aa0e2c44681b718be02bc0db852903c902be47182f502e6012c023881b030e2f0403b80ae85eb2d544608b0b11c60c7c2008173043e2d3431b856506b60c6c40287cd0fa60bd433940af815e06ba1c5c96d11910dbe2be872085cb2d241b7832880ef021403b4105811a024c08242bf82461e7a0fcc0791085065e2dd8373087a041209bcb45016a00c45b0889315ad01b63148b4f05ca2584578838b0c4e18a45a78b4905ca25840368b4511ae270c19b8701017616e42d585bb074501b631382e5168a039c2dc859b0b56183c30d8bcf072e04dc05d8927032e03f41a0802916a212ac046806d007a10bc15f836903f2112c14e8b610ebd04de1cb862705ca25843148b4f10f614a45a28af1169206443d885b90b5616ec09b82e512c218a45a78af1071504de5a6856109a60ae40b88b5509c2106c5a8803d060a0da404481af021204dc44686fe8837274c56483a3889a0a1a1cbc62705ca25843148b4f10f62d145788b490b7216ac2dd848b08c2116c19b828707150dce049800a85cb14f41728b44848705bc12142e59692039c2dc859b0b76242421e802903cb249c4be84cd030d069e51e8494820b00a40c340e796aa2f3c31386290c36183c2d5859b0b720b945a58373169e1ec407381030a3a14a429d8b49020a12ac4f988f1085210cc04c80970872) (ReplayFast.packedGroup 6 0xd345a94155969a07540aa80070e0a2d2c4d18217042a170c2d185c1168a1c0415c85f501762ad410e8a7f0f9609343e5809705d22d4c1788909186a0ca41818b8c849b196c6338aa9058e1bc446688c1049a2d441948b590d5e2d4a163c1d5156a1c145a68155043a29fc3e58007042e08542e08b450e020ae463388cd0246148436242ad812e0c0c1ed8047019505f61b98b5282ab085c10a85c30b4617045a2870102aa06e44b8817d0cb507565a685f5000e2ad45a482b9032e0f1c380870514e621245a2883b037225c445d80bd00be20643cb82f3042a241a0cbc00713462d2a003cb45000e12d438080bb16162c345ea83c7058d03065a68097055a03044514007878e12d45868b4d000e2c3427d8b48800f02f438084a115a6065c22d8919037212d40038b0d169a2f5405d818716920ae42698c6703aa233414d8b52896b2c345a68217042a170c2d185c1000e065c3808ad3123206e432d8b4902fb24640dc809701760ae46338b6d18d6233409384a1095222ec0ea8819019624245a98c350876081a003c197161a2d343808ad30176001c10a821712321c1c0dc865b16922db461382b918ce12ac250845b156a048c4e58a0b117628d440c88e1124a1f2c5a88881006212d2003c197161a2d34380809715a62b545668bd5017624640dc8b490ac213ec55a8173014e319445d8a351032130c41680070f9618ec5a98b490572309c0c3890716da144425584f7140605f225ac4b106c105f60b1817c87770f646114197832e2d4a0eacb6d0de217fa0cbc0bb17aa2c345858ad30e021e2c0db8b4d012e32f4014854d078e17840e280bd032e2ad453f85d90a5e14fc18286ef16a22d645418a8d0c0212ac25489cb096a274446c8053077623dc0ea80ff0c122d222eccb0b161a2d3401483c717aa17840cb8ab515a61e2c53f899716b2180425584a1139623644928a49169225f42ec460983e21002300c54d012e2d2415c81910d5e228a2ffc4ab0eed17de4d488f68bb32c345a68ad50bb602f41df45d58a0e0eda2e8c37902c206fa2e5c47d0535158e5a680970572134c2b18303024206ba2e4cd6504da035c11d8daf0cee0a8c5c48dab156e2e5416a869f0d463a8474589b115fe2dba065c3c70195171676787c08b773aec3648b6683f32d1406181f888ab2d343d188690e89076601481d8832f010c0cb40d3802a004c31580d288a3115422889c687030cf41c044b780a212da20ccb4900a2106221ac01d061a10d22d8c2f7035d16ae55c886d100113ce48e84f28243011c09045a79692063451d459f8b962f3c2e4439580a60e5448d459d8b1601b4489459b895627ec48942cb8ae60b2a2b1cb4d011e01bc1244197832e196a216c8bf14f5009e2168026820b041477142998532184c2b185d8861f116c42140c9878e061c32080c885b30a8c3248b8905b10ba617482f28617061c1c98a14832f129c04b830f032d05ee1858a3702f61bfa2c6c6110c3a2d822c5c0510946244a275c4e509d62f0225dcb490096220415c809709750eae30c88de85832e5416083ab1bc1118e10d82171286118a16ccb4b1b3e2bfc5b782d9042237822c3c0ff121103060608b4c8b0b0cec2ff43fb8c4e0fea2c0c0170e9515f6435876e885f1c1438383a6877f06dc2d6818702c6234a1bcc5bf06c60efa040c37906c9019e30e86b680af16fc033805680df01bc040842e8aef0bb43c9456582d6079a2a4c9c51812270a102cb1110da2acc1024105820a3b922a3c8bb103115162a5856f0a810f5e17883d68a570f0c3a644f98602058c27c8b528a432d4c2ed8b6b0a3a0dec0b081ae8a3b2d4c17c8a508537176c3f6429185360a42285c971169e255460b891889f72d340b887fa89e73dac0bcc6b502f113b622f848b1395139e3148b4f0e021e1a270cb450032007401b80571461133e5a4871b0ae91336010872a892b02e405d89c0886b0f1c194843488e7198c0c3839305de1982237c61911f9117636989991321112e3a2813f0b0e1d0a212cb4d0ef221a409f43f58f461b8a133cb4f13921c2413343d596562d521dfc0670d421dea1dbc50b11250eae1088b4b1b3e2be21d3c1ad117229ea1cbcb45024625021a7c04d06110d060778b4885b32d346da855713410b4623e872a859b0d3c4be40ef96aa02ec31480ef042209de37a8b44833715f432640ef969a18a405d819b0e021c143838b4505620a5c5d88b4b0432086c166830516a203bc008803118ce09dc0d6884b16a62d141e3854d0bb624b45e182d881df2d341668629168a2ec410d8b4b108218b426481b901de24645a9854d0bb60b4216cc91506050b363148b451762086c5a5884112fa18b426481b912322d4c2a685db05e20b4213bc297107e210450c8c1702c62d4c2a6888884eb061c2bb8aec842719ec3468164826f2d5455a82d8822f1e0c3a3405f8bca2b92017c5f5012e0ae4087811718a206ba001c3c70f0a2d24557854d0d5e00bc1948a6f00be1e145a48aaf0a9a1abc017832914de29c43c6878b026e176c3f689151212122c23e848901c206bc180859f04ee0d043438699050621141c284ab18de129c48d8003123104de19485db0ee1017e2ed88d0809317ac55e402f9692011c092878516922d2c01787b1155e15340f78bc102ba12fc60e878d0f160f1c01b8b4903de)) (q (ReplayFast.packedGroup 6 0x103617d85db081906fe5e981be8a8f0bec2ed84048a8b286c05d89f48a872d2c3d1880d0ded15065a986630a0114e6557853914e514fe3e58a768a63189c504405b80b60522297cdbf190d14966f08b4903e608ec5bc88dd190d048619483030241147655a8c448a1712ac4f98097021d13f6380822a89f7286c29244318bb6201a151c4bf054510ae2158bc7086113e60d6821d14310a46309829089eb1534357829a89e3128432141578a3e09e2056cb5116a6176c23d80ac801f003c32d815689a33b0c7628b391d76274c73542ed8c4e27020d5c1ab1691078660c81e105d910d65a881af05ce11fc21a44c9963a13f21ccc7010f6509365a8839904990d9e5a8839905ee0d9a25dc21103b112de31484bf0a8112d631888030dbd121e0b18b530bb61e0223cc55f143d1146228871288e70c041b0446386022ad453989b5043a2abc5a488bb0e2618bc5e0896109e2137c479445b85f6176c63e44418bda17cc42e443580721dea20cc65f11e9101e4f683ff93a22732079c2b901e50fd63898441088e271a1dfcb49056210621d7c62701f90d560288354872b27cc4b789c086e711e43b3434d969e001c3de82ae868325a461a8884867f2dec35a886f15de2c3c4308f7f1eba3daa19acdbf18410bce4b088de8347310c62e86770a9e068a176cea30d450ba642f8692858f209432842b3904a194a080c10116a90ab605a84ba83f300540fc42a3866a151214fc3f5169d0a3e147847281a7086c0694299896e2d220ecc1d912f5019e2b9806683ab0f0c0ea42678422099a0cbc197169d09d62fa821707c2167a11cc73f0729067e243829882b7067c0ad423393ee24fc4e640d79bc20a8c3378239189a304c1198b9501ae1e82136c0ff121909863138afc81af35945a48cdf0fce0ffa067cde11aca09b45a68db501ae0a8c1198c4d019d07d66b2826d0476304c6f08233172a20ca0d1cb950465033e0fa8b94806700cc0d1833f019d093617b836a83eb36bc6e1879881af36d45a680d70cf219dc2ab8da11b59065e4288a0482ab0ae42ce4143968a123c30241418dca1a6c1c2411f91a60dba073c8c5123102be62d836e815b2d4c5a882fb079e069a052c86305e9028e3e586ae80d32d4c0ae818b147e047c5e0400d96a6176c357818f0cc602b2005c15d1781001e0058cbd1232002c0518b530bb602ec0538ab5136a2abc5a48a350f9632f41e381550f7a001c054800d00d2028c0058a35197a23946324069878e02bc2db800b156a22ec0aa80a316a609942d780a9014a029c4da8aaf169228d43e58835000e01a40dd8b450d5e172a034c0bb094226dc3de859700d207545a24069846201a404c86cf0da6261c0878b9d168901a631887d9169500363dd88a918ca2d142a388e10d5e0bcc5ce8909055a272c0658bc30e3612ac023800d006e0a7c08c817300d203540a088e2815f22ec0058b530176029c55a89b5155e2d2451a87cb02aa0394057807f028502be380815500162ad405d8a350f9626d405188bb01ca12840548b53014e2abc5a4882d078e1ef45a288450d5e1ed423e829b0e262dd40dd8591169602bc0734143968a1abc181847d1085039e31986e109f22b3c31740e596a6176c28e83d4815f2b3c41087d8814b002c0518a35197a239c63240a396a2002c05d80a7156a26d45578b49146a1f2c65e83c702aa1ef40038701123222a46328b45037222ec0e3881900be2d2c244803d124626141798361113a317c3ef8b5300f22f0414f80e515020574633801187720352005c00b1689003638080bb119a011c4c385cf0219002e5a480a316a22d640cb800b03522d4c2ed84bf00960044007800d0e020f1c01480310a9a0c4c5af86af01ce002c0d4870106822d4c25f854d0d5e2d2c0aa85db0022003c00687bd0ed602bc3808341001606a45a9854d0d5e00c40aa85db0022003c00687bd017631a418180a518ce0a8410f878b0b2502be0e3878b0b5a058c3ea85e70b260be410f80ae81cf24644548547172e032c46681ef18ce01a415e81430b0d035615482bd0b0d002e0058b530992055406a81550bb61ef43b5878b077d035648c81b9049a061a064c5130e7e0f52005c7011696065c1e3802902aa1ef405d8013002a024c0058079019217042d185b316a603544288c170a1624645a487850b26087c31f830110fa101c13a848d08b610ec2a18987042a224a06acb530a9a2d2405d8155032e028c5a88e691696367c1518ccd0fce19bc3808cdf189a36a405e8db50126002c6f08ebb0cea08e46d6867718921a2c160846313621a4c1e883ef1ce6134457a86a71aa220945b986891d863b743758029032207cc2d98b531e921abc00182cf01aa129c0fa894e81ab3aec6088ab50b7626b448e8a7f0a4639fc6a88de1002a004c666870119be2d2c2ab8d9f0fce0fbc7ae8f6b0d76359429880e705ba3b3c7a880d50f8e288c36e84e9075e0acc4d784f504c23dcc7ba8ef90a2211f418181f884eb0bcc43e8c3508b6190a0fac4350605039e55d89f312da13bc48c40a3832e0f1c0aa8b490de209d4049800b00f217042d180a303ea0ca407342758e0e1c1400384c9156a09340c381b905da1df42c2424d836e22a463281c70602179462d42158ada191a0cec19d04e905560aa8b4883ab11f42c0415583aa05545a685f5078e) (ReplayFast.packedGroup 6 0x28d44078a8d038e001c5748c59031d00b6016828e819b2d5455a89b5169a2d540668b45052e06345ad81d116a503365a98b4d16aa2d6c1e38007168a1ec461e80cd10d203dc06887190d5e11f460e829a819b2d345aa8b5b07de3b3c75d8d5110ee2f5c62e854f1bc22e540d181f3000e359458e8b7917f232641e886a51cfe2ff46688edb1de22d141e387b10bb63d241678b99187a3d742ab8db519be03743f385f30f8226b448e8f6b0d76033423e80b90f72330c35787b502820a6a066cb4d1aca33346da83cd17ae2c745bc8de116b639fc2ab8f871df2029c51a814b019a1e2c30b88eb1b3e17120e8c3c7000e30f42ed86af183a1fb423e848f197a052c30b41418e32087c19740dd999a2f5c58e8b7917f22d145a685571b6a337c3f385f316322fca068cc63050103361f78ebb16a2148c7348e7f1b6a2d347c38ecf1bc22fe47398e87171e1f044ba865f1ed6033436686c70a6e359458c4033852e063401980dd0672034206dcb45065e049406d40b7982a1b0202fcb5518e22d1405b814108fa0f0c5aa81d116a2017c3488ab5128e25245a98a3504821ee4546815f99861abc35687b10e020d7c2ed815e86db02641854343969a023c37d830b042e091a0ebc343093a2d6c5a685f50f161e3441e8b5308d21fe411e81b5070e29e20a0cb550f622bc465b8b0316122d6c5a685f503a22d4405b8b4500be1a445ed8ab5015229cc4a48a350482087437e83d90e82258454684750e4a2dc41c680990282182c2fb81d683a32d4c5a28053016e118c3978b55156a017c1b687b1174a10fc1e182a1198a074423f855f0f721abc17d8bb905ce12c43cd8387117608740da84690cc619aa231cb5500be02dc00b81d0887f1ec402f8b4506da2e943c6878b0542331405b8b5503a2014c41e84ed07b2087455a80a9044614145a94379968a00f423f82ef02c2030c1bc436d96aa029c02980b7032627845a980b716aa017c0e880170abe2d1405b878b0f1a2d543a087b100be001c3928af1196e2c0c58483d90bea20f40c9803d08fe014c55a850508c61dd43a8860b06da087451a893108ea1af44738099131210fc47b41d1968a2d3466b80a7169a2d6c3d88b0d07b2074223ac83d08e913b637c84750e2e1c62210cb4516a211fc01e80170ba106665a2847f007a157c57180c300ad02de5aa80a718c6017e5aa805f101d028e5a6897112e6087410f82b10699017e105805f16aa2d140cc8b5280bf2d540538b5500a62d14051842109da1ec42ff8b0d00be2d4c2dc8b990b6e1fac57580bb016e31640c989c11386278c25582d70f721ccc2e78cd316a20bc4120892716e201a4559894689db2d345cf84ab092910860518b450f1a064c3c58b5500a610843d8805316aa2d142ff8b0d00be028c2dc8b531732001c3f581931382270c4f184ab05ae173c302875116a110865a68c27173e0ae455a8cbb0af612ac51a8a0b13961084276830111c208745a888bb007a24945d18b528bff2d1c5a680070bfd14ae00c801b12a5028e0518b53168a2d540cc83f38f0a029a0ccc053184a2d345ad847d0bb614ac00384a1017209740cc810d064f2e741f941998f62087c38c8b8b02d30fcc35740a381460a9a06dc21f145d028e43d820b0eae0f1c3d88b53168a014c0b4878b01b606642ed8b9916aa001c4e08ca30c2e278c12082d7173e27643dc8b4d141e181405b8c5916e221ac193871914fa028c3da40db96a62d145a8803d0abe1abc30085c10bb60c4c24482fb0fda151c3e78ad90772036c06a810c8c0b014c5cf8b4d0f6218141388c3d18b22e74158810c8c0b21ac193871914fa028c5c545cf8bb62e642af85c10a8e2e7438c80db157d0bce5a68db50aae173a0ccc2f31496242c0cc4601968a2bc45aa8007038e2d342ffcb9f095627022f9c7611ce917b629a8ab517aa109228ace6908c214545ef45e1827e037c31145d9905a273213ec9c9017609f44fa45cf9b3e07022e5c701162d17061e38489007a157c2068c1d15010d9648c83648583317461f82c088df33345a285c0831f108c4e0402d831e00b2000c1690f160eac30c846f1216000453c40ed818603b22e2c3ef1d9e3aec7358ccd168a19642e28975019a1b3436385c18ae21f9a2ddc2e1115516ce274881116b63ed225acb4d0f461b4c40484b48b5f36d454d8d6516010d9649f8364872b1c141ca424b9232092a1f1c229000a0f8a1f3c3e7123d14be30c8b3c87e71cfc4a343658d7206b209fcb4d162a04fa170c18d03260d4a151cdb70a5d0a365aa88c1156a1b1414682e0850b013c1f3426383220a8a048c4690122061a0a0c2630e1a0a140a086b0868f1e141a94243868e189c1f9403b96a2157c5a6803b06ca06bc1cd839d0485114623d84508b5b06045cb407380e60ec202dcf5d00b5168e25584a306ad167617d85db1479165e24480790a8d02b65a984bf16a2152c056456592b22312056c33d0159114617d85db081a28f4228452f96f214ba28cc1b9043914165a880171726118e17782f708d2030c39785190cb606d4043846287af13141eb41f783d6159202dc6b300b504b62828b6081e70964122402f81e6186c30783c703f610ec21b81f7063e079c12f816f025a00ba2becb550fb21fa43f2857d14c21afa2c8cb55161a27941af4581920227122b0c4c7147d))) (q (q (ReplayFast.packedGroup 6 0x31742a78b9514da30643528f491d762bdc76d8ef1059e3e1c6d48bf91ce63a1c5c787c1135a247440a8f5105ba1b1c0768536838300ac5aa8d5103e6036c1f78ecf16a2148c73f8de11b6a2d342ab8877188619e47348be30d3e2f5c62e854f172a29b460c86a51e923ed46cf8da917f239cc7438b8f17be3b6c77882cf199a2d145a88e690fce3d242918de10f46155c73f8f871d9e32f46b2815f19be09e416d8b69153d036e02b80db03822d4a0e6c2dd0ae21b1a0e0cb45007a11ec1ec8b4d0abe176c17d8b990e66004407ac8690f46172c38085ba80230f642cb8481002226ac33140118172157c13d8a3f065e004437440db96a6036c5a68057039e2d145aa87a3197a057c0e640db9f0e00ac7da8e7f00ae2d142af80b9072e37845a685571b3e35446da8ccd0fce337c1598a9917ae36a45fc87631d9e07cc15b85f31d0e21dc62e854f172a2ff45ef8edb0dd607043d18b5507de2cb464c81e10d4a3d2416781cd0a4632f401e847b1aca1b045b489ad123a0cfc0dd832f024a03d406d81ef043e12143c68193115e1c6414586191042284a0e7c869168a1e8c50085cb0e020a841708ae30dd907362388996838339fc6f08d51199a2f5c6cf8da917f22d342ab8db5168a1f9c66f82b315321d8c76781f3056e17cc743887718ba153c5ca8bfd17be3b6c37583ef165a32640f086a500ae02e41cb802b007a3ed47c38a011aca3d2416781cd1cd6148c1ac86c116d226b40e041cd9e9235946668e7f1d9e11bc5b489ad123a0eb419f82dd0a560b6a0e0c91d10ea0cfa0cfcdb5169a39fc3b1851f1631059e60e8b51089e11242d088830e261abc49781c90f961f420afc4cb0f1a0a02081c2a1168a00f423f855f00be0d8c5588198816f0ce402f405796aa0fcc5aa805716a22d4c2ed83c7016e063455a8b45052e30740af845518f627ec27e81030d1d057e73f805716a2148c6da8b4d0aae354443b8c430cf239a46668bd718ba153c345869f168a00ac7a483ef03e63be47da8f871d9e337c15b87e7188236fc6108a6d18321a944c18d9f0fce2f5c66f8c411b7e2d442918e691df239fc7678a9b0caa39cc7438b8f19363b6c778898d083225d45b485371aca0702081c1cd0fd9015e05b8b5500ad033e0c682970b81015e55a8223033e0f1c0c68b4509120a5c1f5803d03e21c6c0f68b5314360bec2e085bf00ae04a402486ff16460424592885915b102de6f08d5110ee2d3411d8c5d0a9e2e541f780cf0aae36d40158fb51f0e3d246b28de103e6354477c8e7f1d9e2d146668b1d1b3e149454d8c9917fa2a6473a87631d0e07845ef86a51db6260c778898d123a20547a889750f822da463d8cdf0fce02dc0ab400590a208a400285de81db359426440cd811e10f448640a9809e0f5c234865b01d901ae1738a57035d017e01e855f05de2cba015cb4500561c0c5aa80a7019a00ac5aa806b0f762d1402f80a908fa0f0c0c98103019a087c5a28b5500d61eec23e805f078600ac5734103943a12bc2ca8374815311f41e18b0503de07ac2ca8c6c80d700ac066873880bf2d5463880cd00562d5439c8c7b168a013c02f83d9093a17d455a8b53020629cc0548949029601ac10e410396a200f423f804f093a30f43bd8b93049a0df41bb82ef11e2059c11e818b0d5d017e066802b0e7231ec1a4805e80d711a40da836d08e9017e066802b16aa1ce463d8333014e075c5a8402b96aa31c45a98b55198603342fa8b5500be033455a8b45005601ac08183c3029625243a8847d0f7228d45468c3d0d5e057c6114103987a1abc1e1847d0f722d44521899718ee165466a406b987a2ad4053880f146a1e2c0c985f50bb62e6a015cb5504ba0334015808f16aa30f45a286af02061ec45788cb716062c242fa8ab500be28d44a4814b000e0f643a083bb0e4a07f4234800700422bc45ad8c3d168a1ec45a88505002e11fc01e8b9306020bbc0cc80c3054201ac39d8245039e11e435e8c6080572d5461e8b450d5e040c5aa87b115e232dc5818b09019a17d461e805f146a001c1ec874107761c9401581fd8ea22a341c68b6313e20c52015cb510a0a005c23f803d0ef60d8c0154103819a2d542fa8c3d18f6029c4b08193000e11a44e088590bfe0ae404b804b0d5e12ac5a88393114610a401e8927029a040c3d3417985722d141978097035e228c615835104a6096c254882281e311a41c940cd819a082a068cf6b01e205e2066cb53169a2d545ad8b45019a0f1c2ed8bbb1732034450d827e82b73d7427940d1968a2d345aa80cd17761ec412080d1060e1c04140840f18b21e2c3c6885306be2dc44e889ed0bb103463ab80cd169a2d545ad80d107ae2d1402883c708fa176c5cc8733009e12740c9873f14fa1f2c5e08b9d02ba2bca068cb53019a2d145aa80d114361ec45a68b0d16b60f1c2ed8b991776063c38088a5060e21a4120818d052e307402f82010e0222941838b4d10d22d6c1e385db1732063414b8c1d0f161e341af86170fde276465987ed05ea00c40ad80990daa08740dc81fd0c76061a100ca7518762a2450b8a8d0d5e1dbc17a8b7106521fb431b80990daa25c44868483091a127c0d685f1134e080213fc297031a014425382b103a32c6c38987b504fd071e4a68a7c831f0634522832681a32d4c5a68b55168a03345dd82410f62) (ReplayFast.packedGroup 6 0x12040608bd50bd617c405384a700a22d343d1878d032618643ba8a13043a14bc19589f913d6026406f894f0c0604a44498853138e076c2b5866903c503060088b5516a600cc5a88cbd09022ad4539801100a2129c05c82bf009e0f643c681930c321dd410e81b5065602642c5890d061610a43fe82bd07ea05ac1c781e28067014425380b9057e0ccc01e855f014e064c35782e710ea16c45dc401b9aa221dc1128c5d0a9e37845ca81a3193200444a88b4d0aae36d40f9802b1f6a3e1c7678ef91aca2c6473a8c9318323d2400d8cbd1df22ad44a881f31aa23e1c7678d9f046a2e3c5ef8edb0e9e1bac4c1898d123a20547a8897516d209e47358155122e03d44dc896312be186453e821d11de059200dce690a2a118476d874f0dd6260c4c6891d1b3e20542b886948023082c5a28011005600cc2fa8b53063606345aa8ab5052e307406083c718f60a0c24585db00361fb2060c011005600cc5a984691436084415580ed0066025c008818d16a6286c01582110dea0aac14885f506362d5465e8469156a03045a98a1b18d6187c0c6855f126a00f41f58b5f03e2271c1fb810916a6157c06d85b505ee293a084c8a309562c9407e40c196a20554255859b0af204ac02983930d0603040848a8681db0f1c25c85db111e2e642628c9e8037251c357401184162d4c5aa8b4501da006c0088e691cfe37846a8887717ae31740f98b5101da359458e8b79156e2e5453683ef1d9e148c2e486a51e9200ac7da8f871df231ec4c18ebb15ee3b6c778898d123a20547a889750f822e3c74385251ce5006e2408cbd0bb60f1c01984690bea0ae404b80bd180e128457081d50172043c1568437087618740908663030e006c0b081b902fa1bf428d850701ee27ec58f823905c903b65a2803308d217d415c8097017a03b424083bb09422b840ea816110e210ec30e815f001903b61f78ecf00222d442918e7f1bc239a46a88877188633345eb8c5d0cee2f8c34f8b450fce337c6208ab7172a29b460c86a5005600cc04b82b916aa32f47a483c703e617d47da8f871df203b44c18e731d0e2e3c5ef8edb0dd6263448e88151ea225d43e081550956166c0f48047067d057e2ac889282ab03f438383aa8293057c3c582808213202434287f70fea1b2c41440f58eea23f2076cde11aca03e2062c097057217d4269851b02c2085c3318502802303d41ec8b55156a157c0198469168a005c2ed82fb132e2ee465e893102122d145aa80f50066005c55a89970abe0bec5dc8931197a00f41ec85f50f4600443cd8a73070e22ec0c980c50d5e22ac16284a080232d545a280f500660bec2ed83d90bea03b4008410982121e6c1c388bb029227ec18a4109821200420a4cab500a61cbc3d581b50cc617bc0c34109807a005c1ec8ab50abe17d404b8c07017212844d5810f0ac6272432d810913f6017c38089dd0a5d03b63d18b45007a2ad42af8097180e02e4250810f02120a0407684450a31042627881550d5e05844de8193037d03d601583c70bb62d14244803316aa03d4084874d1d7636dc1f78de11aa221dc5eb8c5d1b3e31245ca8da9007a2cb477c8ab503e639fc7da8f871d9e05246b28b1d178a2a6c64c872307a23b6c3528ef1131a135420c89750f821d8c54c851710262cdc43a4149968a1f9c0158ebb07de354443b8ccd17ae31746cf8c49172a36a45968ef903e639fc7da8f871d9e337c15b8bc519321c8c1e88edb0d4a3bc44c684d5083225d43e087631aca1422084cb4509120bec1e3803d197a2ad42af85f5012e052421c850b0d061bfc07e823702120eac1b0414998f6025c15c8b4509120f1c2af85f5029227240bc80bb014e30ac0c986ae82f32d1401e855f01fa0bfc2cd83f9008e276c540819317a5052615c8b4508d217d425c84d3098a249c61540f5968a122401585db078e0fbc6f08d5110ee33345eb8c5d1b3e31245ca8da9007a2cb477c855f03e639fc7da8f871d9e155c6b288dd14aa326407a8de11aa221dc6668bd718ba2d146cf8c49172a2cb42ab8da916aa237452a8c991cfe2ff46b287a300560f1c1f78ef9156a07cc01985f51f6a3e1c7678c7b19be3d243f385fd1cea1d8c74381e117be1a9476d89831de2263448e88151ea225d47768b691dae3d747b586bb02923dfc7b98f75177e12cc535851114ce144c41781791672134405d8e6b138a31640e08a7c81eb3aec3a687330e460f4407a8edb0d4a337c77887e7131a17f426a8763038f1f044ba841883832a3421140ed8e022d143d1886901ee1c640cc40db879621ec1ef83e1168a2ac45ce8c6680672d541f98032818b1bf458b40578612252c0d8403381b6015c5aa8b4503822d4c6cf8e7f1b6a2d342ab8d5110ee2f5c62e854f00ae036c0198e691b5236fc6108a6d07de3b3c0158b4d16aa015c06d803316a2148c73f8db50aae354443b8c430cf233345eb8c5d0a9e39a4345869f18321a947a48f5d031a2d1414b8c1d0c56031423e81f3156a3ed47c38bb10fce0ad416c8b7b1ce63a1c5c78c9b1db63bc416782df123a26b45b485371aca0bcc0768cde83832d4c14b847d031a0f6455a85db148630743a687ed0e6605840e340ed96462d92019cb450065036e01580db1aa20fbc0f98fb50382367c7678b510a4639fc6f08db5169a155c43b8c430cf239a45f1869f17ae)) (q (ReplayFast.packedGroup 6 0x1d4c7a48bc1030a07bc6cf8b7b1aca019a04ac1911962153425f80b90942211431383d908fa1f6c2ed806905361bbc09280470fc5023e5a685f5077501ae5a280b90942211400881911962254c12183d90c4e12fc0388ccd04c207cc6f08095011e180c1508c1d02ce2dec6b2806a812b153405c83d9000611f44c5829b18361382047c011168a090c05c84a1108a0644658895303e6378410f832f1aca2dec2d0806b84c2189c6a88f491b3e019e7ae88771886337c1128c5d0cee39a45f187e718822adc5ca82e91cfe29b460c8ecf0d4a03e47398b5115262a2c16786b30aae2d542fe853716d226b448e8f6b1efe16cc7bd8f671ea20b7416d81d51b69016e42589e8807717e410a40359eba24747b586bb1ea219b43e38f670d9a204436384e90a6e3dec54c8f73096604bc159402f963a2d442918e7f1cd23d747da8b531e9224746cf8f6b15361aec54c853716d225d47a88c7f0f8e3d9c20b8b2702720a4c5bd8f7a805b0f242ed8cd8804b367c5e2401b804a1fc43f9801a804b2d342fa809714820f1c0fd82b90322176c2a6897b125600bc023804b0652196c0a680c4803717d404b8a41070e1cfc310401196aa0fcc0128b450036004415585f5006a0f1c06685a716a600ae14b83c70bb62e643df402596a637846a8887704762d140338847172a004400d8c27005600d40548bbb0e0222940fa8ef916aa35941f78ebb03e63ed47c38ecf1e922c741518c9907a21a944c1802503260b8453a886d10ca2a3409e802d1db6016a012cd5110ee08ec62e81f31aca2c745bc8ab7172a0f1c2fa80cd0bb62e6438980a91df20fbc767802d1db63bc44c6803b1ee612cc5bd84eb09ae30744848573004900b623483c71d761e7473485970059019e008801b184e00d438083c70bb62e642fa80cd0f4621a407b87190f6a1abc50e85590aba0a9415d823f04d900ee7a4815a806b0f1c01a803b18f501165a8855f049a1abc01e806b05ce1ed4075877a80772d140608b53002200ac00d85f5093a013c23480350e0200ec03380450ead019e0da836d0655011610e81b9152e011201dc5f5093a013c23483430902005c0338b5100be00f423f855f0cb6025412682e1043e00ea037c08f00de091a04ac01716a2157c1b3846900ce12742fa828f0686025410b8713121a091c2ee81c3028e0884308845f10ba1dea060c035003603045a2874118f503061e38b55006a31ec01a80c1088a1e8c140821d03721c0458b82a101ee004405a8b52818300d422280c10f460a0410e81b90f1618643808b4501ee006c2fa801110b229e4253804f070e080c11e842902e208fc267403580221ce400dcb5516a63d240748ef901da0fbc767802b168a00d40c682970b8239a475d8d5110ee2d3400d823b18ba153c2ab8db503e6359458e8b791b7e30841e380ff0caa1e7476d8ef1131a310c33c868b05d20f443528f5d08aa3ed47c3898309fa1ee448e80d081ff35446b28b1d03e63302076c0e918f6006a074c035168a004400d802b0c5611dc0748b510e0227ec65e814b0a5d03a62ed83c7031a0a5c60e804f07ae11f43208a5f1542195c39684d918f9036e26f84d908d9035676783ef0d4903060a781510f1a04ca05acb4516a200f42af8199066611fc1b14035806a2d4a031c021003e00645a280b905a100fe11385eb159500d600d8b4d168a1e8c00885cb0502214c3c5878d17762d145a6801b10d21e8c380871901ee00440288035078e176c5cc80c10e261ed401f81c9022202d405987c303ee1e3a01fcb450b820f1c2ed8b9900c6042c08986e7007e0aa415e83c70bb62e6425387130f6a0584396894d0ab2157406a80ff15960c042f580490d520ea441184bc81832d344c9843d06a220341e0847d0e3e313a031c4a700a2074201ac701169a21a430c852f080e27f438f824105e9006e5aa8b53006a004425380510036286c33380930562018c27d802b01b62d1414b83130181036e01580350022129c028801b1436199c04982b100c613ec309826f168a03062ed83c7031a049c0948b990e262e740e4855900620124368403596a6004425380510036286c3338093031a13ec0158b45006a2d4406d80e901820f2c42c8841014d0306008801b094e13ec0288a1b0cce06340498b45006a2d4406d8129024e063402882b10596030418985cc81d32ec415882cb0252129c0288667012606341ec8a8509021f5c4dd871106e6271c0748559126500d614b803515c60a3a06dc011169a006c25384fb00a2286c33380990c2618ac30f8b450252049c158818d0f46173411385eb0ba60edc06083cb082221641ae8839165103062f5818f061a111c37f4033873e2b0a00dcb551aa221dc66f82251bc2068c62e854f172a2d342ab8db503e600ac7da8f871d9e2d1466682b70fce2de45fc8c9900363aec1f785f307a232743528edb1de2030406d8b45002200cc5a940db9cd23d241678d9f15362a6423087c1135a247440a81cd1ea1030600d83ef1d9e354443b8cdf044a31742a78de1172a36d40f982b716f22fe45a685570be63aec64e8edb1de2068c64c83d10d4a00444a8802b1f6a3e1c77c898d09aa35945a287e7199a337c0f98d511d9e367c11a8b8f038d006e0088d5119be08946f081f3056e2de45fc8b55168a33343f3801b01722d4c0198b51197a) (ReplayFast.packedGroup 6 0x14f44be80f116aa2ad40c88cb1002a025c15c859b05fe011c194401581fa02ec15c832f12fa03c40c88cb10a9a12fc04b85f5184e025419482eb0d062e7402983da80032d4c0338011168a005466683ef1d9e12fc0008aa105b23aec6a888770aae337c11282c1032232c418983c70a6a17c40608e690f3a3b6c7788de11256068c64c83d10d4a3be44c684d51ce62d442a685db17322e746da8fb51e92006c05d802f00a2129c3f1884500d2066a017ca930f8225d46cf803480371e8c0338011168a00540018ccd07de3b3c25f800115420b6475d8d5110ee155c66f8225058206446588313078e14d42f880c11cd21e7476d8ef11bc224ac0d18c9907a21a9477c898d09aa39cc5a8854d0bb62e645ce8db50fce07cc60d82af183a1ed46b28329011a313c047855508c20144017401596a600445a28001002a02ec00d8191007a154c5af803b1e92019c77c8de11aa221dc66f822518ba2d143f38ccd18822adc5ca803f16aa005400d8011097e154c38387050f46212c27c81630cb900fe73585570036367c1638a5501ae3264008800104c639fc5fe8e7303c203544c18f5d03e636d42d786591516263448e8f6b0d76359401f403b897e1bc40c884690572025c07883a5100e1c5463589bb042e175c19d825f1465006e5a98b510036148c5a28067002a333406b8de11aa221dc66f822518ba1f9c6208ab7172a39a41748e7f14da3064000801103222d5465885571df23d740f98ecf10963d2448c84a5030a1a944c18d9f058e29547398a931516263448e8f6b0d7600ec024c5f5004900ee7ae8e691bc2155c1128c41058e2954739887718ba2adc5ca8e7f14da2d445498a8b131a24747b585231f6a3b3c6da85af153214dc5b489750cda359420b4025878e14d200dcb451cd21f9c6a88cdf044a3334620855703e637846138bf91ce6367c2d78a9908c23d246b28b450fce354466f822500ce00546668c411bc2309c5fc8e7310ee317455b8b9519262a2c06b82e903c2035477c898d09aa24747ae8f6b0d760004008854d097e19346cf80bb094e014415f8db50aae2d540f98ecf04f22da44ba8f511ece1f1c2d98f7b06e22b0c5bd401596a63d24008800100362d14378803d0322154c5af802500ce03f425580151bc2354443b8cdf044a31746cf8c49172a39ac0f9855701562cb417482631cfe29b473981e101aa3be43f389831b6a39fc7398de110ee089462e8c49172a29b42ab8ef91eba3b3c6b28ccd08de067c5b48a8b135a24747b586bb007d005625f855303220ae4078880700761c544dd85d7002a0cec17781d3146500fe73f85571eba2d547da8ecf02ae2da44ba8f510cda3d9c3e384170b6614ac51383dd1ef500967a4806700360044000826313a6270c4af89631aca148c73f8b45165a1a7c6f08d5110ee337c1128c5d1b3e31245ca81f30322155c3d180ab17fa306407e89f913d631bc62c8cb11df21f9c7ae8b551d9e016c10e8ccd0542214c157808f183a04f473a87630b422a2c35282cf00d5006e5a98e6903e6155c3d180111aa2337c5a28049004a019c5a880ab1ce6378443b822518ba2adc5ca8e7f17fa2a4c5458c430cee2f8c291869f03c2035477c898d09aa274c4e1896312be03f44fc89eb18de31647ae8b5500b608747a48853055e247409e86b5003500965a98b45094e0044028856f16a200040338191097e153442c83cb12c6257c10e87c9045a244c049819b013e1372000cb530022183c30d8191168a32c400080c116a200041f78ecf00222d1401f8de103e61f9c6a88cdf044a019c6668c41056e009475d8e7f10ee317455b8b9517fa334476d8ef10a46035c34f83d10d4a3be44c684d51eba3ed47348e7315261f044ba865f1ed61aec63f86cd0d8e14dc6b2808e8183176c1e385c109120bec14e829b0b0e0ee4561403f8a9a06441e385db17322e74307861b00a2010c25383c50fc6061c0ae8bc10e6607c40f6871309062d84046803e8157354466f82251b3e36a46f088dd14a9025632d81d8811f367c2fe4049844a2de4650400180222d1429e8997168a004429e897d00ce2d5400083cb072606dc07a400180ce274c0088191168a32c4307861b0f463be43f38cdf1eba2d540f98d511bc23b3c00089d300220644658854d0c1e186c5e787a316aa12645c38c6f089a1c14383895f0c3213e43b58163178207bc0f881ed138e0fdc024814509fe110c28781008003000405d80b318b221644e28d6512c6257c10e8131148e2f4c3e48c3110a6333443580ab172a03e429189eb1e9204f4047853d0a5a183c30d8bcf0322014414c8913011a1c4c1fa82eb02da0c34057858f0865023e73f8bfd0b921a944c1806b8d66006a000c011168a2d5403387a30001006e73f8d6519be07cc6a887e7199a03e45f785571f6a3b3c00d80dd1b6a17cc545898d123a3dac7bf8b271ef63d9c7a8897516d2367c36040018a7a211455a897d032232c42a68bcf0bb601a400085db12fa0be44ce8b9703ca061c0ba85a9145900063da8713173a06bc1508b75130e06ec1978ac3115e024c10f893105161ca42c988b500022482033cb53002206445a28cb1011e00445a2809500d61c1466683d9168a02e425080110c4e01ac42281911962254c12184bf00e215341308b5116aa07cc6a88de10e0e212c27c891902c6)))) (q (q (q (ReplayFast.packedGroup 6 0x2d4c5a68b450006006c008800510a21e8c2a587cb0fc22d4400782310d860a2c3aa802d01ea2d52016c977045d006e00882611921000e5a28b4d0f460044000862916a60694658854d005a2d4c5a2800318f600442a68001052e069400d8011048627ec5a6844510d20004077854d0f4606944e983fd12be00bc5a687a30022000431482c916aa09cc55a8a69084900be25b8b55043a1cfc01f8337109a2a243bc8b0710a612941c687dd0995006e5a8864b149a065419e83788007000400880ef168a0a5c0d28b53196218a450d8bb10432086c00d80fd09562e2c0178b53002200040d28b4519620a5c50d862901de006c07e84ab17162ec410d8219199a0f1c02086f1060a000a020c001002203bc5a286291762086c5a9854d0432066c77c8f49034a32c414b8c1d0b423b3c5a685571aa221dc66f822505820b6473f8bfd1b3e31cc2a786751b6a19e416a8c99143603f4255884512a63064352898316f61f9c0f98e691ce62a4c545898d008214dc6b282f280833d247da8b6912ea3d74590402f96a21bc4182864107260baa016c0cf00562a841e38b5101122d5410c8273005e066c2f6401b852e069465883d909422e2c3148bb105620a5c16682c900070bac32040018002006c1c18011168a06445a98cb10006154c01e8b5f00362d5402a800100b6010463d848905f6265c5dd86ab15b220c401683b480b72d4c0208b45195a0042020c04116a5000e00d8001070600043d8801b16a22d140088b53000501060088b4500021ec400d800380821c041e3822b006a000c5d2401b8002006c5aa805a80372d4c5a2806b00aa00440c88cb116aa006c01d402d805a2d4a00dcb4500221bc402a806708d2006a035c011168a01545a8819116a632c45aa803b00cf01545a2800112c2274c2fa80070776270a01dc469017a00ea02bc8c7119d015602a8b4d00021ec402b88690c7a2d4c00880031689015e0008b5500b6015c02a8b5500ce00041e58b45091200442a9819101462d4c65882fb0bb628a2033cb45091200442a986f116a60bec2ed887d00f201f45fa80690792019a02bcb5300022d5402b805b800e065a02bc3c700aa00043d88b45169a00445a88b55000e016c033854d0322176c5cc8b9d16aa001c6588003069a2f4c60e80350f6a0ca424581bd011a313c637842b0aaa0e1c0298051156a09942c8867d00ad019e5a280110a9a06442ed8b99173a12fc00080070f62328c4f1803509ea1ee438c804700d2087c3f1802e80b7176c5cc81911962128405c847d1716050427a4055969a0004674403f8e7e15bc212400f96a2274c07d400196a6004425f803f00020f1c0384001801e1c040008294807f003c0088001007e2d340ec878504cd003e0358011097e016c0008851168a1bc402a80670bea0ae404b809500ea00445a2805b00d6019c04a8097057212fc2fa80550de20004428800f0f462d540008851037201ba007c00f0e2901d65108393074a1e1413e80710e2a279c19781b9067605ec48c8755120a1bdc0b980f280cf0154035805b0022152c25f8b4500ea176c0334075878e122417d8aa10bb619742cb81a701360c12033cb4500b600441308001169a12fc3d1854b16aa21444878785156a054c4fa859310e6186448c8a7f0c7e21ac4e7830109b61994533850080ab2d1402d80110de201ac0478095012628841c98c27012e0ae42fa84bf16aa01544e487ad09a601d40dc833b02f624641d784ab00cd01d626986f114420e4c2a58187124e01dc143832f095606bc1d782f7123222ec29e8ab506d60ecc4924055968a016c00886f100d6023c04a809314420e4c25f8097057217d4307861b04c2152c0008851121e027c2f285d30b32134c124807503720cec0bd82ef00aa1dfc3aa81310dee0cbc12c40558c3206b448c86bd138618d4245805480eb0e4c04b82b9030e249c03a8077065e31ac03f807b035e18d40b182f704aa04b427b409f80222d14000885100b601ac04786f1097e024c5108393012e0ae42fa854b16aa09d4182818702f60bbc2c288bd06d60e1c1818ab50a8a046c1bf810c80cf019c2cd405580aa096204ac6f10a9612fc1e3848905f60254206854706761cc420980d9112e038c5f340938002023c3d18b5510a21e1455a815313ea0a7c48c87f10fe6126a047c01100b62d140358093011e2d32049c3c70912176c17d854b097e14f40d3408f8002004402d8b4500d612fc24385db0912152c428854306a214f4474406f82a624644fa406b8002311a033c06f0269003e32d839302e2003c12781630a8500fe3d1803e80b72d545a88b59000100fe43484e680770ae401740358322307427a40158aa20712000cb53002a00445a28001006a00541e38b450bb62e6400881911962000431387010742122c3dc87b5004a2d340ec8003183500d61e3892b169a12fc0388003050100963d188690e3100560088015169a17d400080250c4e31ea00ac001002a31ec0088191168a153401e8b5f0f4612fc1ec862709020e0419e847f1376097c24981490b9602fc081401580022d443d18148800300445a28001169a288415c8015017a2d4c017c3c70322153465885db17322e7463382f1019630740f7832f01c2334a00dc0bd09120c142bb8186802b2d4c0088001169a17d40128b4500022d342fa80670022) (ReplayFast.packedGroup 6 0x2d54000851d00a62ad446089f300722d4c005896d187a330c1ad887f092a001c024813702e6018c02b8c251699002e01c8b55000223044f98ab5124a14740298b530016003c05e8b530bb611f41e7848101720014008847108d61874498872f0a662b0c04882f1172e0edc1d181ff0bcd003e01d809a801700e45aa8001118227cc55a892516a62d343d18b1500522d4c2ed8b55000223044f98ab5124a00e41e780630172002c0c8854d196232b41668931158606bc19182f9122a06042a0400b96aa00045a68b150f4623044f98ab5124a280c4a4800f16aa000446089f3156a249400580b9007211f45a687a316a6176c0c6829714b2034c008805b106e02543578a5e801f003c053842f106a0a341698afa801f2d5455a8f87000223044f98925001602e475d80391aa221dc6668bd718ba1f9c66f8093156e031400782d5018e0f445a6809f16a6176c7ae8a0303e63d246f0808917f2359439180dd1d8600d4557832f07ba009c3538ac5059e1acc0608aef017e21847bf8a9d15be1b2429b806f148500d67c380b90f462d4c2ed8ebb1e9202541888bd3020e296403383dd0d4e2b1416786b301822bbc05f88611efe2a7456f86c904f614da014c395013606442a680350e0e156c014896b18ee020a01ac395118227cc55a89250a3a27042c083c712d6122c10e8bd30069026e04d80a680072d540008701156a00e45a98b4d0006009407b85c116a1026e1ca8ab5129223044f989250f1a087449f8a7d118a272c3e584ef064a0bf2005cb53007212045a687a316aa000410f82bd00b6002a039c70116a6009407b8c1c80b301f4039884280ab007c2664039807200046238b5516a6176c5a882fb091231c425f854b000e1c2c4748c0c809327040034039800200e44fb8701041602b45a98059009218a44e0896f12d601544e481d8809301641058b530091016601c80478eda2d3201cc039184e00044f98b4d00021e8c5a98851008e016410f82b10b26243c3bf893f010721fc1e387b880b32d34023885100721e8c2a285fa808f0f1c5a687a310a2011c10f82b10921011e5a680470f4621442a2832e808f082c01c80510ade2d4c2ed808316a6176c105803900a20164000804704162d343d18851035604c40d081a916a600e4394806506a9011e023859e810707745cc81ae80b3000401c805104162d4c29a8047894e109c4894039878e2d4c10584bf0bb6026c6238b510912152c17d8781081a165c2ce81a7068214a4182853b008e00e4041836900b2078a04dc00113e62d545a9820b0bb613746238b5109120bec51e8b530bb61e0404d8b53097e176c244854b05f610342cb83050682115c1de8a94815b2d543c283f3015a125a066c76f0dc1031e73f869f182a0ba2062cc430ced03067da886e817f3ed458740ab93820b5c4e1406d80fe160a00dc8b300d90026004801a814b10b40d6403f880200fa051c85107c5027e435888a812b153429f4013802607e200ac60f0029024e5eb8c4080db266c65d84ab00d90176000805d156a31c404781830f55023e5a8847f16a6005c2af803d0b7a0c0402f800100ba0e2c2b2821d14ba2e94210408d969a2c543d18ac110d20e2c4ff8ab511820fc45068a0311622e9a044cde1169a155c6da8a991b3e2a6c650407b969a2c542f0401196a62d4417d85db132e157c008407785f2036a03ac5ad122901c605c812300fa261c04e882680af2d4c35787a301ca148462f8b9d0a4e011c02b400393fe072c5a687a3162a000a008c011105501be5a985db079e157c22d82fb002227cc374893108ad017e5a8846900be030a035c5670b7d002e5a883cf132e157c2cb8451067220ac558800a80cf213c429810480b72d3458a813f069d0156487841a8097087c14c4041805a0a0201fc1e3063e05cc10f87fe805f1c1c49f80e6805b1c044fb878b0f1a0d5a015c1730de206dc5a6849f0ff60e4c19780970cb61bdc122833b05de28dc12c402996aa230455a8b4d162a1e4414680e507aa05cc18481bd009a1c4c290821f008e079a00dc0a5169900462b08b52801f2d346da8557066900161e78430800300440008268800721a4225400196a6000400884bb16aa000c003800f00062d34008800116a62d1400287b1003600a45a8854b05f61e5450d82b1065e2d4c2ed8c350195006e00d800100220f0c379802996b2003a00dc003002200a2007c01116a600040d28b45052e307465880ef000a003c1e3822b0535003e0088001034a2d4c50d8b45052e32c4077800500561852002cb4d19d2000e0018001042200443148a1b04ed000e5a680030eda2d1400880010c522d4c50d81a50562001439b8aa10bb60f1c2f585f104d6086410d8b99001e049c0948303040e30d41788641009607742b4825f10461832007cc6705e2242420a841f130d00165a68b45000600bc002800f0036274c3b98b5510a21e8c3c28a9102a603d40aa895f12c626e430c89eb0eba045c33f82131202242c47d857d060225e44d9400f802200043148b55156a006c3d1815317621bc40508b5314360ac41978629034a09ac10c821b0c820e4c1828a3303720bac1778585137615a42b680c706d60e1c07e84ab108a06bc45e85e50bae1b0c4f784c111f100165a68003168a006c5aa8b51000a1e8c548815301ea003c01686c2805f)) (q (ReplayFast.packedGroup 6 0x2d44019800b0002000c0028b51007a2d4c2af8ab511822c5430387a308fe0ccc2de824d060206bc2b2816102fe08742ad8919121e06fa005c32d139e0cc450880a713aa159453e83d5105a25fc4c083170199001e0008b4d162a000c4ab8b530a3a27cc4608ab5197a014c551845d140600145a8855f007a130400380098002000c0028b51007a2d4c2af8957169a2c544f988c108ba125430387a3016e26ac23f877b06c211c423383010c5a01ec2b2840b043a246406f8352800f0cc450889d708e61592002c1830495000e5a98003097e2d4c00085db000a1c044fb8009000e2eec1e3800d16a60f1c0048003098e131423e800a801b10f46274007801200145a9800316aa131c2628039000e13f41e7800b81860162004c001000a2d4c5aa8003007200241e3800d00162d4c00184c5156202f2006c077001a176c0278c7d0cc5002e002870100022d5401c8b53000600245dd83c7048208145a688690db603dc02880770016176c63e8a84801722942a489d905e90026380838b156a32f451a8233154614e43e588d918ed00165aa8b530072000c0028009098a131c4938051057e00e45aa8005094e00260318006800b001405e8c2700022d545a980030cc606cc01c8007154627cc55a8cbd146a004449f84ef11b224644e64005878e2d4c2ed8b9916aa00045a6800500722d4c001800717760a9c03b80090e0e2c543d187570f1620d4509893f027e013441081b1037606bc0b4400996a600045aa85db121200e40018007177601443d184c5098e249c2a488cb00f2198c0d9803100122f4c38c87cf0f16087c2d1811880131c6c0e4400781360002002cb4d00062d4c0008b550bb600e41e782a700ee31f43318011009e2c5455188c1197a28d4146814b061223544948364800700e45a9800100060024380800b0322090c1e380050a92006424584f4800b002c01c819100062d4c65880070bb60f1c0028c55035d002e0048001001600365aa887912de25ac424400b96a6000c05480068013001c6138002800f2d340038001000600245aa8b1516a61e8c1068173077e090c020400996a62d343d180070002176c38083c7000a0094005807d0246018c00480408017001c3808b4d01ee00e40398027035d00262a48a1b0285001e007803900062d4c2a6804316aa002c5a687a3000225b42ed87eb000e090c204801500422bac57484a7001a278c1a280090032015455680b3124e004c0ae85c306f6067453185e2801f2d540058b53169a1e8c000896d00062eec3f5800704822bac57484a700122d545a9800317762d34005801d000e003a004cb4d0f4600044e080ab08ca002462c809914361a0200ec00112da1e8c3f58ae915d60904003819305c22a244358b7108ca0ffa005c03900062d4c005854d00860074010cb530bb600840028069072100765a980390006002c5dd81910ade15340008b55169a2c5402884b5002a32c42ed87a3060600b43838705017600a400c8055003a2d4c0c8854d00320154241807d095a0c3c4b5893f09f206dc0b1811f06f62f042f38085138e0fb410780b0803b047400e808507a60fa4057402d80722d4c001800b048600045a687a3002a176c2a4848b001a006402a80b3078e004a014cb5500022d3458a87a3007206bc38981bb006e22bc27c896b10420cbc2f481b0802701f42a6819100a228f41d882f1013a1164229836f02ba2f044e384ad057a244a006c19119621ed4389804b0e31002e5a985db00720a9c0138013078e000401c8b5516a6176c00182a70016009c1818051001a129c00e400d800200e45aa8b5300062eec153800b004e0c0c5a680bb0e0e014458a87a3035e1ed40dd82a1094e046403d880b043e1e2c509804d0019007605d8b4d162a046408e821f0132077c3ff83010ed600ba006c93f1131002e1538b530006002c2ed800d00720a9c013400d801a004e00e82f9019500361e3803916a62eec0008b4d060615244ec89d116aa2c543d180130f161e3449f89c1095613ec006848b0f722d4a006c1af0f6a1c4c0dd82a10e3215fc04c800d0afa22dc3ec401380722d345a9848b0bb61e8c5e98c1d0fd9003636f83c102e6087c2ba400b80722d4c2ed83cf000a2d540008b4d0f46000c2518051017201ec038847d17762c54014803916a6176c1e78005090202e423e8003032606340c58a750f96002c10f82bd0f92164c456872b02c200341bd85d5002500a600789bf004e06bc18181bb006e0464035821f1426013444c402796a605a2007cb53079e000c25180710072176c0028713017201443d1802700722d4c35787cb14ea00043c5878d127e2d4c00185db16aa003c10e80a5117e0c040648b96804f0c0c3da841d0231003e01c8b530d5e15640b083cf090202e4027847d0bb601445aa8001162a1e8c0da82090db201b41f2803f104e210c20281870ae6224c272816b0311002e1e780b909462d4c2ed80510b160464093812906060584006837b00ca1434283858d0b8d00165a982f900e9000e5aa8001118227cc55a892500161c042d5800512da1ec4585839907fa0c8457282e3000609c43a08724800b2d54000800b071623044f98ab5124a00e45a98003001e1c045aa8ab516a600042988005129211c4119899711b228d2007c28301360f1c016892b14fe14f446c89968017) (ReplayFast.packedGroup 4 0x165a88183140e0012004c00d02b1001e001800718f6000c000800717922d443808b5308fe00242af803d016e2d5408a801708d2120402f83630ef601741ce804f050a0e6c0c3865b010e10d40b7800b0012000c000800717922d4c5a8855f08fe00f45aa801706c61d0402e8285016e013c32d805f08d2061c043843502de1c043b68347043e100a005c421008a009414e82e10882087c1f385a504ae1632004c0030002001c5e48b510e022d4c5a687a30eda21a407b8719016e02d40468b54800f002c0008003000e02ec1964007800e21142538008801b048c4ab858906622d444eb855f007a210c030898707120202005c007001202e425188448013001c09180010006255c4f9849500160004001895713e6125400381230012022c00640098002000c4ab89f3092a001c091801f169a1e8c5aa851d11822ad465e8aa300a6280c002810d00122d4410f813f0631002e2c4833116a2275c242884300fe0184005800d87b6014c28e8b5480170cb4383839512ae0cc44f98b4d0f462d544608ab5197a280c50883a7102e25fc16140078002000c5aa8007184e255c28e89f311822ad465e80531546280c0028c25065a0cc43838c7113aa29f41c2831d0d2e1da41a5400796aa001c5a687a30002000c4ab89f311822ad465e809f000a))) (q (q (ReplayFast.packedGroup 3 0x1d54015881a801f00042c48b5116a60cb42af895706622ad446082b9142200bc0dc8817060225fc4c0865b0bea025c55584e307b6207c0b988cd09862dac12884f6801b064401e86af02762a8c2588ac30b622b62004c007000a00045aa8b53048614740298c24800b2d4c003800316aa2d34002800b0a9a0644357800112ae27cc2c48331092a2d444eb803d001200140008003000e2d545a6800b0b122d4c5a889570662275c4f984950a9a06445518397199d002e0008b1512ae02840a98aa30a3a28444f988c1066205dc2b2881708ba25fc4c080a3036100165aa8001169a2c54001860711822ad4002800704c1) (ReplayFast.packedGroup 2 0x2d42004c003000a31ec002800116aa2d4c00384bf0006011c38081150f5e0fea002c009000a0ae45aa80070002000c4ab8b5313e6230455a85890662125400d8b5113ae157c006800700060024000858916a21bc44ab8b5513e6125400282b911822ad400d8b53097e2144050800b0a3a280c029800f0f5a)) (q (ReplayFast.packedGroup 1 0x400289f70e02001c4ab82ed000a0004001800b16a6001c002800304c62d540068009000a1c0400180011792023c196400d84c60234000400b9792) (ReplayFast.packedGroup 0 0x196962d145a482890006))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 17, ReplayFast.get4 done.1 0] = [0x40008140800840000004000100000000004004000a000000010200080000000, 0x40008140800840000004000100000000008004000a000000010200080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008140800840000004000100000000004004000a000000010200080000000, 0x40008140800840000004000100000000008004000a000000010200080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 17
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008140800840000004000100000000004004000a000000010200080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008140800840000004000100000000004004000a000000010200080000000 (by simp)
  refine peel_all [31, 45, 52, 85, 87, 102, 114, 156, 174, 202, 207, 219, 226, 228, 235, 250] 0x40008140800840000004000100000000004004000a000000010200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j13.mp hpred)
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008140800840000004000100000000008004000a000000010200080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008140800840000004000100000000008004000a000000010200080000000 (by simp)
  refine peel_all [31, 45, 52, 85, 87, 102, 115, 156, 174, 202, 207, 219, 226, 228, 235, 250] 0x40008140800840000004000100000000008004000a000000010200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j13.mp hpred)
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
