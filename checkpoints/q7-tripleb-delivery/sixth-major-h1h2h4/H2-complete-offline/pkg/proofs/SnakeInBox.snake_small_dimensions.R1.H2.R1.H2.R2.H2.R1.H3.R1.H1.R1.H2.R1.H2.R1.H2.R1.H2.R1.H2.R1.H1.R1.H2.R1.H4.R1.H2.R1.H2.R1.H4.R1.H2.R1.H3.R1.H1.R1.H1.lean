import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10e1bd)) (.fork (leaf 0x1b617c2d81b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x720d419815) (leaf 0x114a27)) (.fork (leaf 0x15224444809) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2b45288d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233448851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023f460881)) (.fork (leaf 0x1722644a889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3a472865)) (.fork (leaf 0xea1cc2a835) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbbd702de)) (leaf 0x10f1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842e851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13625c49883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61d439853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1da394668c5)) (.fork (leaf 0x1822c4578a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3746a855)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xcad8e240)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742a84d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2b44888d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6589b)) (.fork (leaf 0x108a0f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc4782f) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21a433865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc357f2fc)) (leaf 0x1ee2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1c61ac33863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c63897)) (.fork (leaf 0xf61ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3b85f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd259d338)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xba16c2a84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635469893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ea39452865)) (.fork (leaf 0x108175) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbfd782ee)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac32863) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61dc39833) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61b43584b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x103145) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021f43d83d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xced96242)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10d18f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61dc3a873) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21a433829) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c53867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xc758723e)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca1d434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x10ea1b)) (.fork (leaf 0x10d197) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb6d66234)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b435865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa212423809) (leaf 0x20230440841)) (.fork (leaf 0x1762b45582b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x20220430841) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xd5da4346)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023c4768b1)) (.fork (leaf 0x1922a444809) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x5)) (.fork (leaf 0x1b627c4d893) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1d432835) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbdd742e6)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae31c61847)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x10e1dd)) (.fork (leaf 0xee1cc31853) (leaf 0x118629450))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1b235c6a8d3)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61bc3686b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10817b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x121892)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742681d) (leaf 0x12789e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2444788b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021c436851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da394568a5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c69893)) (.fork (leaf 0xe21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11620c05803)) (.fork (leaf 0x1c629c51883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e43a869) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0x11f80e)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x112a23)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb4d62234)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x104147) (leaf 0x720dc1a833)) (.fork (leaf 0x1762bc568ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239464869)) (.fork (leaf 0x2022043e861) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1742d81d) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3746d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc5382f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10813f) (leaf 0x7506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11e80c)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0xe619431823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10e195) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec39853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb0d5a2b2)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3182b) (leaf 0x105603262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1941a825)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3d877) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd0d9a244)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x10aa13) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16224447889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x115623444))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d21c434865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ce38c63867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x120810)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1d436865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1422644b889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14624c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12589a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c4778d1)) (.fork (leaf 0x15226444809) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23646b899)) (.fork (leaf 0xda1942682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2f45682d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023c460881)) (.fork (leaf 0x1b22e44c889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3a472865)) (.fork (leaf 0xf21d432855) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbcd722e2)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842c821) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a625c49883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10a169) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x10317b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcbd9031e)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19631461883)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11218d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c437831) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c69853)) (.fork (leaf 0xd219c32829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14e29451883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e43b869) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xc4581300)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xe619c31823) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce39471863)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11a804)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10760740c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1622b41882d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x123816)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742d84d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19626c45883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21dc39837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc0d7a2f2)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a232462889)) (.fork (leaf 0xd619431823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc728e3)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61bc35863) (leaf 0x131832))) (.fork (.fork (leaf 0x109145) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43683d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122814)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x11318f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee1d439853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235462855)) (.fork (leaf 0x1d21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1a432845) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x114197) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239471865)) (.fork (leaf 0xf21d439835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda19426845)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da394668ad)) (.fork (leaf 0x14622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x124818)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc21742d84d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13623445883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee1cc33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea394628a5)) (.fork (leaf 0xea1942a835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11d88a)) (leaf 0x1722d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0xe619c32863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc29833) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61b435863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43d86d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea15422815) (leaf 0xcdd94242)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2781f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c434831) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x14620c11803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021e434839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x108153) (leaf 0xc658523e)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1a432845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb5d64234)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10c147) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1e23b4728cd)) (.fork (leaf 0x20220438861) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742a81d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2444688b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2c45782f) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1cc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc2d7e23c)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61cc31853) (leaf 0x138840))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61bc3582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee19c1b827)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23a473869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c244)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f851) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224446889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc31853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba35462895)) (.fork (leaf 0xf21a432829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc9d8c240)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1d432845) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1b22644b889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ca38c52865)) (.fork (leaf 0xea1cc32855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb9d6c236)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3bc738af)) (.fork (leaf 0x18628c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd8daa248)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b616c2984b) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023c4778ed)) (.fork (leaf 0x19224444809) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2b45282d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1a433847) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e460881)) (.fork (leaf 0x1b22644a889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ea1d439835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbc5712e0)) (leaf 0x1722d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842c851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16625c49883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x104169) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x102a03) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18e31461883)) (.fork (leaf 0xba1542681d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c437851) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1de2c45782f) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xd219c32849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc3d802fe)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0xe619c31843) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a472869)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd2d9e33a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xba16c2a81d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19623c45883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b635469853)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ca31452865)) (.fork (leaf 0xf21dc39867) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc05792f0)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0xd619431843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2644a815) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c728e3)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xf61b43582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x107145) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc53827) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021f43a86d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcf597242)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x11018f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1d439863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235462895)) (.fork (leaf 0x1d21e434867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c71867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc758730c)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3344684d)) (.fork (leaf 0xd219422825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x110a1f)) (.fork (leaf 0x110197) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d439855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11b806)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba15426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x12622c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x104159) (leaf 0xd65a5348)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4748b1)) (.fork (leaf 0x11e23445883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x85)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d42a835) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11d80a)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c63847)) (.fork (leaf 0xd619c32863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1b43582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d875) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xcd593242)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2d84f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12620c09803)) (.fork (leaf 0x1c62cc51883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e434859) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x101153) (leaf 0x11f88e)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346584d)) (.fork (leaf 0x1c61cc35863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x139842))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb5563234)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x109147) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1d239454869)) (.fork (leaf 0x2022043c861) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd4da2246)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742a84d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15a2444688b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2c45788f) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10a13f) (leaf 0x79072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11e88c)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0xe61ac33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x111195) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61ec39833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb155b2b4)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61bc3584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd159b244)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f859) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14224446889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622bc56891) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a432849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233464851)) (.fork (leaf 0x1ca1b432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722644b889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb956b236)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x133836))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2c45688d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd85a9248)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b616c2981b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023c4768e9)) (.fork (leaf 0x19226444809) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b42682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x20238460881)) (.fork (leaf 0x17627c4d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf21d42a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbd5732e4)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10218428821) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16626c49883) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba36c668cb)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1b435863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x121812)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19631c61883)) (.fork (leaf 0xfa1742a81d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2444788b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c436869) (leaf 0x13583a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629451883) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43b859) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xc4d82302)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x10f1cb)) (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb4561234)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x101147) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043f861) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x123896)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2681d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1962ac45883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3746d89b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5388f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635469893)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10413f) (leaf 0x73066)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc157b2f4)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b232462889)) (.fork (leaf 0xe619431843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc29833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee3cc738e3)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3184b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10c145) (leaf 0x15a29416825)) (.fork (leaf 0x1622a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c72869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122894)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2781f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x12223c46889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a433829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc8589310)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1a432825) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13225c4a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb8569236)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x18622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x124898)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742d81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19623445883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x87)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ea39462865)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbf57723a)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0xce19431843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa25449815) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61dc39853) (leaf 0x13783e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1be36c6b8d3)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3182b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x102145) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f43d85d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xce595242)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21a433849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x18620c21803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e42c839) (leaf 0x13065927a))) (.fork (.fork (leaf 0x109153) (leaf 0xc6d8623e)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3346284d)) (.fork (leaf 0xea1a432845) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb6565234)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b45588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x20220438841) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd5da4246)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023045e8b1)) (.fork (leaf 0xc21742681d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1de2c45788f) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69853)) (.fork (leaf 0xe21a433865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x610a212422843084)) (.fork (leaf 0x1be27c4781f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f23c)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd619c31823) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xde1ac2582b) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x620bc1682b)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd1d9c336)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842e859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x12e25449883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ba354668c5)) (.fork (leaf 0x1622bc56831) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ba35462855)) (.fork (leaf 0x1d21e434865) (leaf 0x130830))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b452825) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1de39c63867)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x1ca19422825) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc60881)) (.fork (leaf 0x1422644a889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xea1cc32835) (leaf 0x125643274))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba56d236)) (leaf 0x10d1b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b43582d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2c45682d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1de39c5786f)) (.fork (leaf 0x13224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd95ab248)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15fc2b5443f901e1f9221ec8a7042910ee13385b081230244549430b8ace2a6a182c30b060a084a1dac315076910ce47281c511d510ae5498159048910463a88757078d102642388e4880b23b45a288ea8807295444388e488031b9c1d743f992d625b410a43f394aa2a6a1f8c94b129e2a9a1f1c59f15250f1e47a83c687b724fc49c8aa687930e7c1d0821286c30d8446483c791f2089a1dac30f04250ebe366896d0d590ea63998b2d0e590e8e54b845108d6291c1d143a5822a045c10b43a39076274c4cc4395910a222410a4361952a23140e488c886ab0e641ca821286830e741cd8212867f10c421b888312610cee1b98379042d0cde7988f4085430a846bb4335854235d2199c2a11ae50cc61508d70865f0a846b740f381e63222192c0f3190d0c8e0798c84860303cc64142ff81e6320214ac29518f50bf614a8c7885f70a5463b42f9852a31d217bc29518e50a5e14b8c5c85eb0a5c62d42f3852e3162178c29718ad0bbe14b8c5485db0ab45ff42e5855a2ff2171c2ad17f50b7e1568bf885bb05cc5ee42a5854a2f3216dc2a517950aa61548bbe855f0aa45de429b975e0abc14d8ba085af0abc5ce42d5951e19ba166ca8b0cad0b065458622856b2a3417242b395120b32158c6c70e610aae118864d11221922151cd8b10963632150cd6b000235b214ec07b00e1069e0d3871085330d240238350852f314411a8c52852b31bc63882938daa2a5a0bacc5f15ae3182079cc7d047231fa070c0e11851002e0058c39185205d4005829f055a30e40798bef17fe30440058c3b1832308a0bacc0315a23012079cc2917ca2b345f3400b856203cc1568c01053e2fcc1558be3054a2f4c0ba8295052e0a6414e829300163cfc79e8b628017002c5b8429385262dfa14ec2a117110a6614e8b96852f0a645d34295852a2eda0bac2a3178903ce156829f02e60a941548c15182e300c6028bff17de2fc45f28bdf179a2efc079829b052e2e7c5d08b9b171e05d45c640f3975e03cc5d442b19832309a157c2af171608ac5c642af852e2e3a156cbf5046e2fda14fc17305562f820b9c2ad055e0a7c14d829717622ecc5d58b9f17422e6c5c7817317190abe1548bc0855b0a945e742ab85560aa41518bc285570a945e842a99772000c5dd42a5978e08c45e442a3852a0a7c5da429585320a545d24299853a0a645ca429d85420a745c342a185420a8c79e8f3b16c10a8e0058b6e85430a4c5be429f852a0a6c5d1429585320a545c94299853a0a645c2429d853a0a7c79d8f3916bd0a7e0058b6c853b0a4c5bd429b852a0a5c5c8429585320a545c1429985320a6c79c8f3716b90a6e0058b6a85330a4c5bc4297852a2e0414b82991e6a3ccc5ac429980162d9a14bc29316e90a5614a82971e6e3cd45ad429780162da214acb7705272a345b9400b95122d92004c009162e002a138c009162a002a133c0091626002a123c0091622002a11ec009160e002a003c00915e2002a002c005156e001a11cc005156a001a11bc0051566001a001c0051562001a000c001155e000a11ac001155a000a118c0011556000a115c0011552000a113ca8f15162a8a10bca8d15122a8210aca8b151e2a7a109ca89151a2a72107c00b150e0022106c00b150a0022104c00b15060022102c00b15020022101c00b14fe0022100c00b14fa00220ffca79001507a6535800a83cb282c00541e19412002a0edc95b001507564ac800a83a7217400341d190b6001a0e5c859000d072642b8006838b214400341c3909e001a0e0c84d000d06fe4158002837b209c00141b9904a000a0dac823000506a63708006834b1b7c00341a18db2001a0cfc6d7000d0676353800283371a0c00341998cfa001a0cbc67b000d064e33c8006832319dc003418f8c8e000a0bfc63d000d05f631b800682f7184c00141798c22000a0bbc60f000505d6306800282e7182c0014171800e1824002416f800e181c002416d800e1814002416b800e180c0024169800e18040024167800e17fc0024165800617f40004163800617ec0004161800617e4000415d800617dc000415b800617d40004157800617cc0004153801217bc00541518bc200220a7c5db001105362ea8008826716bc00441318b4e0022097c529001104b6291800882571114004412588860022091c4410011047e21f8008820b10ec004410386020012080c2ff000903f617e800481f70be400240f785ee0012078c2f3000903be178800481db0bbc00240eb856a0002074c2b30001039e158800081c70abc00040bb855a000205cc2ab000102a61548000814f0a8400440a5853e0022051c17b000902860b98004813f05c4002409d82da001204dc169000902660988000812f04bc0004095825a0002049c0a9000901de052800480df028c002406d81420012035c09f000901a604e800480cb026c002406381320012030c0970009017e037800080bb01b4000405b80ca001202cc0630009015e0308004808f017c002402f80ba0012016c05b000900ae02b8004805300b4000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2a4c0ac84de8013002424d446f801211ba2b5c00914f50ebe11a83ae880308d4200447388e62a62155c6910ece0aaa217c517001210bc2dd85e48acf015c0158110891b2a6c2b58b050acd043e246810e815708dc05546438ad62a6a2b1c563153515b62b68a9a800f001c41046418e222a421eac3d5152918fe000882c8c7b091c506463b93862a5a31cc9cb152d18de4e28a9684cf099c5374635800a217a319c9c1152d175e4e48a9684e309c42eb463191962a52317c8c715290b5604882d48c4f000415b462391922a5211ec23d12b9186611a813487a70f4c54a43d787ae2a521ecc3d915290f761ee8a94889308f4224461784721b9230ac23100e1184e11580308607001418141af835e2a42033c00300cd06ae0d58a90836306c454841b383662a42272c4e5153113a62748a9889cf139c54c4611846a1ab211fc23f152509061208a92854f001c153424384862a4a276c4ed1531183e3868a908c1b1c1c548460b8e1e2a42304c7091521181e1388a768c0b289c54d4603801229ea300ca23153517fe5168a9a8bfb28a454d45fb944a2a6a2b2c56515350bce118864885c700242f242a985e60aa46238c3f023a30f2154c2e31832307415485f9980602cc60245f79a7a09f469d45f59c5e12ac71845f38fc62ccc3f341ad835a2a4218cc319063e084a2f8c2e108062a5a2dfc92b168e24c2275ca9909d613a458085be8bdf32fc39f8cc08bdb115410942b18e6e0ac20cfc3a9033e1cec11345ad8b5a2eb22d1c5a31e0917ae2d18f0285c70b8c619459f8b3e2f622ccc59917d117a601f805b0695179e126824b042e0b142a183508bc7087c56c82228bc337741bd8dde8bbf38bc47d8e308bbb204c4a986a10211176e1a480f706951766190831b125917563a681e7044e174e00282168ba335444098d4e8b9f34846828cfc8b9b034c56780d08b97250449e83090691172640787e08b8b1a3c3f045c18fe61f8a2dfc321125516c61a885af95760d32271c3c90add11ce2758afb09c50b961ed893085bb23dc4798aa681b7036c55d80d6855b2a4c1248242853f14640c084ee852f11cc54d429581e612d20baca9101e609e40d6417387d223ec54a414b84561862079c14b0d7e2a42070c891111a085206fcddd0716377a05ec92f169624aa005c1750b5e03cc14a82a518da0a5c17282dd001605cc14f82ad189a30f46278c031832037c6018c3d017a2f5206fcbdd17e203846018c3d01be2f92070cbff17da2ff46098c2301c230d216ec2dd181a306461042e598320b946118c370016313a2d7c187192d05d66558ca90b5e32640ba8c9a8b5f0a9463482fd064a0bd60c38c94854b0bd42d782e3186e0a941728c248b5f312c1718c311852312461f8ad318790b8e1528c1918410aa614d8c08854b0a6c16e8c0e85370b8c2d785b1054a0aa42d6829a8b63167c5ed45af8b322faa2d6cba900aa2eaa2d5cd5d000e357a2d4cd99000a366a2d3cda7064236a22d2ce6b12a639a2284c5091daa27dc76b450995223b542848ed68b473c042a68efe8b433c841388f2285db3ca40048f2a85cb0b7460982ed0b320a7c5f742dd85ca16842cf82dc8b4316645f6459f97aa021c5eb41879916061c64586f11919061e5488c8d030e2a62151c2a3152d1676126807f043d08ee11d8a928b332f940488be68b2f2a6c447852e8b2720ec46645918d8e1cba2c7c99b168626720cfc729033e1cb22c3c509053109161228a928b07024c037821c8ad315a454d45538e162a422a8c04f06c9153651d85831535150e124824b049e085c1c6851d154914e60f781f1042514ce1d2803d01a914be51b895f145909f63fd827d152114b607782168a5713cc27e8aa48a532a9414482490481149e54c850103061392292cac90441148e12581450445147e2c3824f043d1476279838f06a1145612581ef0272088a289c46908ce084a288c36b15820dba287ca95107a24f44478a3709e10c861908a988a172a544648b43119513d619d834a89e3231454a444591de111447244df8496090a26bc23b04820274266c24d042d13163fd84230987021406944c185021f8a25fceb913ae3aea25dca95044e192c1e388ca8973243c4868915044e12de3a38aa6896b0874562822089672a642758aff09c9098668882611a2512c670288b11c0d10f6454843c895f218410a44ad914e218449644ab9212240c113449b92aa126a254ccc519b5129e68882511a2512964778b1f11d1128e4668a948883114422044a19096271224fc6ed093b1acc356449b903629ea219c191086512662718a98892f3ba41238eea888b066422244959d723aec4ef89e1044d124e14681108923089c41b88cc891f2544202448d9596042a245ce011c2d122673b823d1cf1120e7858482890f2c0c2b544858a320da222dc45b1e29120e22d8f1288f327444e78aa688eb29445248aa688e715b4575856288e3271c54b446f94a2205453d446d952e270c5ab89c688d71ae411344658a320daa231c58103e615a2230c7650d5910ce52a84050866066c113445f8e721cf4553445d95221c6c392870a88b73c3c1338f10889f1dec3bc8214889b228c4508214856b0ad4225c84b152d111e5488709165e1c1a220ca9b03e61102222c1d3044d095e68882571a25110e41e8a37132d0d861b08a948883) (ReplayFast.packedGroup 6 0x3620ccc8ef03322392308c61104291df67138e3c80e701cc30a47779af20b2c6bd42e185c2189a0bfc60902fe182a3bace9f0ee73ac4760477182e6085a3b7c6af0b4a116c332876d85ea120c192476b99de341236bc6d715311d8e32888ce8c3b187c10a414b8c3a052a248ca9506c20f1c32884908ec32a6427d84b28ebf16042b2475d952a20f452384f08eb32a543288700816b02d405b8212859720fc1658a948eaf140402083488eab08fc56d82408e9f0854393814a8e931dec388870f089d1cd637b87e08e5f1f8459887e68e572a4428081490e5606140d6472b952214040a482bf0e3606b2393c6f50de60852392c6f709c91c6e0c182128e2b2a9c23c89ef13351c4637786ed04291c3e30f814a8e1b02d4367470b86962bd41a74709952a193452387008b0f0a642c3870793ee2a4224ec6ed09391c0654a883d0cbd1bee49d894308f11b9e4b0896304291b96419863e8dc713e436b46e1805e015c06c46df842614e409a46dd93a6275411346db8b0215342fd46d9862202dc36146d789ca2b8c27645ed88a617b2261c27909850a3e143828f15491b5640387f10fc91b4e54d858103f215a2231c46315351b460fe81fb04251b3e13c807901a51b2e40987e08a0b2a44282814903562b7c0d646c9810a0f52362ca9104f204f40d646c3806e062c30946c18d0e0bca35fc08515291ad64b38969042910964a0842515291ac64a0893d0a0201041a541bf837a06fc319465f952a24f4278465d89f20c24274465b8102035a32cce971d5d0cce7458e5f0665195e71a8e488cab0bec71246539c163892327ce0b1c3d192e6f18df885470a8c6e646499b7237322d5cdb91ba5169e2d585a68c8f345c69546459a2e34c2294c5291a0117966758d008bab33ac68342ff85fe336a0c3c187196d171e64f8cb68b87061c65845a9993e32c22d1c32f0cbe38da197c2fb0cba388217dc2fb0cae383217dc2df0caa37ea16fc2df0ca6379216fc2a30b52373a151c2a305be0bec1978d8085470a8c6dd42df8b460b7c3278d428b4716843258d2c8b4314cc3248d188a6714a43238d028a5314a43228cec8a530bfc2f28cdc8a432bac2bd8a930aea14a217fc2f705fe331a17bc18705ee32ca14ec23100260d0414e418785de061c650418d830206342e08a90860b007400d80b10a6500c6007800d0456013c18280308a131d140ef85d488c31bcc4b182350d9a1ad4230449f846a25a43bc849e887329a432d42eb94e21962174c43905d50b4e29082d285af171c17442cf8b860b3a14dc29b185a0b5c2d08c4485df0a6c1778509185d125e24b85a28cc7198c2d14669892e19a2357c6630cd11ab675b8ec68d573ad476346a99d6e3b12353ceb51d891a967498ea48d473a4c75146a19caa166234fce2d1c851a767158e428d3738b472046979c563902344ce011c311a167018e188d07380c70b46819bb237ba33fcddb1bdd19f66ed8df08cf70cc46e242a19a6e0a8233ccd39054119de6868d228ceb343c692467399c633da337cce519f1002e0058cd28cdb002c668429b8cda0a6c605466d980e307a176cf1905d90c9678b82ec85fb3c6478e42f59e2e3c72152c2a519750b6e1528cb880170a940058cbc85530b6c65142a58cda0bd419282fd05520a94635466d85b6329a335c2db19490bb678d82ec88b73c3422d45a39dfa168a334cefb0b4517ae77c85ea8ccb3bdc2f544979da6125a331ced1092d16b676785ac8b4b3b342d6459f9d96167a2ccce670b310cd673283348913398c24485a51ce112262448e7e8cbf387432ece090caf37dc32acde10ca7372c2d4c2a31b6d0cc66c383308647361419143019b060c022d3cd7f05f50a8e19785a70b5235f41518d8e8b5316a46ce45a78b4e36aa150cd4b05410be66a482f88ba3351c17c42f19a8a0bc22d5cd4105bd0cbe327832f0b5634fc2e88d528b5716ac6b0464f9a52192e68a864999fe191e674864599b2179666182ff995e0bde0c38c9c85df310c16b41878b42061c17f82f718c631041774187830e323a2d0cc2b0a13301c60d42af97360aba19bcb99055d0bb619b82ed0b423c9a176c2ed1e5d0cde19b85090b423c92284c2ed1e59125e24b8ee70a123b7224bc4971de116b62d68ee50a123b6a2d6c4971ddd167e2cf8ee30a123b622cfc4971dd916662cc85a51ce916662448e82866b0cd42d28e72866b12247404333866616947374333891239f2198c33106660a8c6cb43338b523692198c5a71b650c8e191833105463652198c5a91b450c8e2d38db086030c0419182a31b250c8e2d48da08603169c6d742fb85f60c041518d90860316a46cf42fb8b4e36b2150c2a105f617446ad42fb8b5635a217cc33505f217446ac42f98b56359a178c33305e217446ab42f18b56359216fc33105be17446aa42df8b56358a16dc2db06460aa463382fa85b7061c64942d785ae0c0417c82f118c90b5e0c38c90855f0b7c2cc859f05b60abc16b85ac8b8b259454b45bb9dbe146c77045439cb639642a18e59084a396a2a1c941152914b61268542856f00041a882990a5a0ada25bc8f711e612dc1e344b9922612e226bc4d7152504d611a818902be04d22c8c7370b2101c6118807900e114be40785c48a4b08c4056808f00e1137e12581450a4a148a24ec2350939126e2978a9a82b3))) (q (ReplayFast.packedGroup 6 0x12428c83790696019c2df873f086e07ac1b682e903d90a1654888510ed2173414285f2814b0294211889b10a6217c10b80fb01fa0f5441187cb146e20dc54b487d8c3221f2446c8470c7d22064238a9690fb081c11f487b947228ba052c76910be2a4c10b83e707c2143455280a50492025410e42e985d20ad2093c12704ea0342097c11f010a16f42d985b90a7615542a3855b0ab204ba3bfc695022e1dfa097c309025d21e64b386e48487211c54b423f9526090c565823e8bbb01242ee485f8272186404e821c90a304f42e0c279043504be0978a91030613a21f2c4230ead04be2e0812f0b821a4c11a8691042a226c1f285c10d2608d43488a390d6a20a454b43e58d6a2144372842309d2025c10e821b0266029c54987cf0496208c42f412f8d2608d434882151136287c50d88790dca1a4c11a8691042a21e4211885d15261a4c11a8691042a226c31f892111de239427483ed07ca05cc0488099047e0294125812f154921e64238a96825f04bc10b485f90b60d2a42ec2cb106a0f52372c8610dc921464238a968eff00f421180d8835f108c0d745c189a21dfc3b485c08eff1dfc3fd821b012e13a23bfc4e90be62a4c37487e5013202943ce813304961dfc42f812f070e21423bfc21701e203f428844d18de213a219ec7690fe617ca156c281043504be1c98423007a0d2a095c043088d047e04285bd0b6616e429d85550a8e156c2ac84d309a2132409586190a022a4409c811f0d2a1a4c348812f0d2a046413a80da825f08d4079814313ee19b4211885d07aa0f9c19e877e823f186409c8a91055a1864548811f0fe61fec10f81330a56108c1f0885b0b99047e548811f024a04bc55281330f3a1ba43f2411f90a203cc08f42ad814a1cbc40982ac814b1da454982ad0492029410f48778ff600f40684867851a2a4a08fca9109f227dc2f986e9088e287c50a87e50086265c3ce82cb02660d1c08f852a82571404548809510a6087410d8133013a09f4053812b0d2a2172095c8650a5604ac08283e1042e1ba43f28a93102608b4024810890cb1ba421f4851913616fc21b8369109e0124428485f954a049408283e1042e01241b4485d89e614ac21187bb07c2036442dc03d042d2166212893d07a9215e10a83f9108e218431f46e18d2a1b8242ac1551525214e51c876911362134517895f152d21460788216909f0dac560836e909b295454b484992be20e652a8a2e906f257c414482d81e606c2415c693087920a652a844d145d077e65f8cc103be079c10b48278cd60a946678ccd0f6a171a0d7c2c909f20d2204fc1ad013e06ba383c5010e0d209610d80a1043d208e16183508f77046408d8aa48da72a6c3dd84690da6144a3ddca9b0b02190c2b681f706811b4e1a086d285df1ec4177479d9026090a1a3c34715f60d3a3b7c58107a90fd6212843707ea24d2350cec10b4a199221fc68f087d170e35a86e485ff16ec656879d1832170c25487b505fd0cde19b876e8cc70cdc33145438a861a82199c7bb0a860cca2cfc3370b3d12262a184888cd716ec33545a78eee169a180c777060116862dd82af0b4234c2191c777064519ee3bb867a85b716ec16d42a98b760aa20c3c2af0b76061a152c5bb05490bee15787770b760bec70f42a3855e16ec3bb82a28a5316ec15785288a6716ec1578532865f0abc3bb85bb065d0b7e15785bb0eee0b7c6fc4821855e16ec2e1481f855e16ec2d08d2a903b16ec15782fe85ef16ec15782f685df16ec15782ee853716ec157829a8ce7002c339466f801619ba32ac5bb0eee0abc32a46af866e1aba24bc337092d19a619b86688b5b0cdc2d645a5866e1692352c7bb0d491a8e3dd86a2866b150c19a45998a86395c2cc481b8f763a3a0d9c7bb1d2100be0d6802f036520662538d1e8fa31f543e88226902f013c109480d9522190459485528a0b2a4402082790a09202e54c851903161262189c379007a0d3a186c30d0626084a404ca95010a16341e9480392be1b744ce466d8d6a19b410a480191f2064c47547ff9d823b0c25f8ea91d591ff641d82268fdf0abc2dd82f70bde12a23f6c425082e24ca3f5c7cf06951f9e13c80d28f9f0dd41bb8aa48f9b021404384f08f97218c49e892c8f93035456280d88f8f2a64280818109d11f1603f824d0445130e020842309851e962c687a48f8717846f547c18bc2379a3d3c3371d661e9c35686690b4a1efe22d86650f6f120c3dc44b993ae2a5a0f2c1e5097119b651b8835132d002e2dd866d0f7e32b43de87b700151efe16d800a8f7b073464c47bb9d0a171474345bb98be03cc63043378b762a62157c2af00860cda3dccf1f05d91ede15482a48d1b1a34316870e8f6b17bc64d47b3829206b220ec41d084e2a923d8cc3f023a30f201ac04f006907260e481c111dd00d601a86128f5f00e430947ad8ae215ba1c0c381042d1eae03d85248f531cdc11347a79d863a9c75647a5810a0c723d1c5ef19911e862c2843a8f3f388c71c429b98320a6a3cec33700860aba3cccde701af36f46e8402d81ae00b406941cd997e073466044b7896e08f45534795878e129420288450cc2089a3c9ce9b1d591e4642282268f1f0bd4192476d88b617ac3b6431d8292086a0cdc4a3033613c218bc31d062e084a3c6c08d01551e2e52a8a968f030004109477f874a) (q (ReplayFast.packedGroup 6 0x47e2f38125023e0b2c09f8a910286217a08fc1250276179c08f809d0bd208d421e85b30b7214ec2aa855b0ab2050427086f1067a12d40f48a1b089e06c20f4ca2f0e5e1f8c0ff88050bba0ab4549883f010a021c42f87cd0c5e07a42504141846a18641498637152d04fe09f8141133117a6548818304f213d20d8c243014904962f382350b7a047c04e85b30b7214ec2aa855b0ab217a42ac853b013a0f742f382350b7a047c21e8125012a179c11a85bd023e10f404e853b0a8e156c2ac88530362050c42f8835107a113c10a872f102608ec04882f3117a24b4190833b0e0d0496548813f0282266441e8501024a109418487568bd31b1419e84b50bd206c414c861905262a5c31bc84d105218dc423844e8533026426984e105322aec19d834c8bd308d421e83dd127a12b42278a2f10990f7654a83dd158e0f5a14cc61909a60d4414c852d152506c629d85550ab6188c42a88950fe604e43f186f10c3104ee2f3853b0aaa156c16581b1112a2a4c0aa813b0c32060c42d41b18b7a08d408f843d0b7e0b2c498842512560c842f381b10b7a08d408f843d0bce16fc1658931084a217c27c82c5042e00f414241b19522060c02085010bb6085c2f481b1105a04fc4cc413b826e04ec42f8a90912b07b454946238ed2188a2f3c09d0a76156451b8132894309241278425127a0f6c12384f9154a179c1c888a2823f027429d8559026628dc08f4133952a108c04283d8823f047c3b484a0823f128404e85bd0a7615542ad85591436288408f808510a204cc548411f952607b454a87cb06120cec383811e824b24b4190812490a72a5421183dc8f6f05740ab88528bbb2a5404281328943226c4268a2e85d3014c24241e5884a24b2099c42307be0f6441f82c910bd047e54b80a51096047a093c2a90b8e19cc33b82a10cf61a0424586970a8617bc6668ce119e6342468f8d330ba20c8c6e08dd51bd637fc7098e271c7a394419a81b30d4a1a9c3d184a919be179467886471a0a169c68d86491a5e192c178864f0602195c6de83330b56379c6fe8e0f0ca638e4726848910363a8474e8eb11d5a3b0475e85a50b3e125c2f5845b0f6d047e18485dd09ba1442052ca970c722cb431b409d8b7a16e429d85550ab6029409382e9013a079450f8769143628542278a9303da2a5444787cb06120cec38384b50266092408f84d3099214ac30c810505262a5c250836e823f2a5418481ed0676223c08f8217007a0d34142883f084a23ec2514707828603cc4cc899d107e1c1c2d845dd8c320a4c0aa8a970bae18dc19d89ff10961442116c619067a2a4c25a822d022e177242ec049021d1fee51b895f10bd188e0f68a9283cb029454a8a37111e2a5c4af8a55145d049609b804106760d3204ec09d16a62a5a04ec6c50612049c0528a95024a2a5c0f28425127a24fc49c8623152e025409380a50b6616e429d855b0ed212d45498133013a092419d87fb007a085c07d80f10a3a047c55284c9112d1fee54a8347107e2172311c72f1022201423c41e58ab616f40938125012a2a5c14982e9014a2a54447853b125a24c4457877b0ed22854227871115261f2c0bd815502be22543f283a90e521fec3fc873713fa086c0f280870c4522be09380a5152a223c2ad8125012a14ec19e85f30ff6086c0438a95146e23ec31144f59522140427a46c59522060c02085010d89228e385803d0bcd225e082836e912b28543eb8805139e274442e897f0c0e0fc243eca9706d20db428d884b0c65082e0248216824b082c44a81270aaa156c1058619067a134c0528a950b6616e429d8425127a12d408f8133152621f41248217007a0d2c0928393154922562de80a5152a223c0938931086e15542ad8619067a137443e833b0a220da40788049042d082e54b82e9024e16f405285470ab6295454a888f027223ec51b8a2f089e1f2c44a84c9112e223c3e5811f0416085a44bc4a3107e0cec1a68abb06a1225644a8a95111e082c4988437067601241b44895842e03c407e851090a71fcc38887e28417109401e823f0416081c2e6446d8ed228f451742e9824e156c2aa853b014a2a54429846d03062a4419e84d30642218451b8835111e0ba443eca930a76156c0f6485f93322ca44cf446d90c206f41908a95146e20d40ae81630d6a2a5c236886106422a5451b883502ba058c447823501e6050c336870702720ba2236c61905262a4c0aa885d08da27fc274865d0e0e267a42eca95146e223c4e789d111f60ba4251862f0a022a44043833d0dd20ab43f2880510220f6a42dc33d15210ba654a88fb0946109408f82e890a720d40ae81630d6a223c31f8242906f11ec23f813b06760d4227ac04103590fb6212803d05090ba642d8285861213d2093c0a5152a223c34982350d22085454b83f9106a23ec423812683db04e412584b483d71ba45484127824e246c31f412f807a1f22093ca95106a28dc251411f81f603f42d840a5846a16cc2dc853b0aaa151c2ad8559010a04bc28d84dd014a20ac34a86930d220854211885d0d6a047c0de89210a1a2a5c52a88ef037e0fb414987bb10fa036a08fc8810c7d029609784db09ba047c04282350b7a16cc2dc853b0aaa151c2ad8559014a04bc26d811f010a16f429d855b007a108c142850d0846007400d83a51136005c19e8851024e) (ReplayFast.packedGroup 6 0x229c43c42cd810e0b32159c2cb05651e8e3d185c78cd6171a466ca550bfd232e184852b04e21162464c12d1549231e3b485fa918b2a6c28985649187144c31348bd946e2a6a45dc83d148e233a45cc149152122d652a8a96915f2a641da88a389f2139244ece5106690e561ca8215037a23ba444c8890cce101244bc50704e1225601b80d888b31f3c1a8445788ae1164109485b8862102a42ac5430d450e2625f8a96870b0e141c48aa490a70bdc40e84a9039a32b21f7c5010f9e0752086c3ef0bbe2a52032c10d15820442030c06100ca087a426c07f01b5212e71c878d90363934244427d804200643f2881309ae0234549406f80de09f2031c07f04fa018a3aac02100322a4c266808d0ea9018e031878d152520e63aa8a92906f01bc049821e905b039c109406b80d601dc10f47a98e761ea23c6c0210032133404680aa84fb024c034827c80c701dc031827d843e09f43c6482b917e23044cb41a98352089a3ffc021003e006426686848b5f02442d743ef9c5e0fbc71847b99d2a3a6c75986ad0d5e116c3dc84830cca1ffc2d248299482181a1c4cddd0712377a413c6e7105e18fa1c2cddf070a377232bc65706651e9e74e87a68fef227c49547d190da36d23c6c7e510260902257c863095d1dd607e8583042d1c1e6828d1a8d8b306417746bf83661dd2350ceb10d411a56130825715491a161d2878c899b092c266465f8f9e1b122fbc04104f203422d7c0ab049a2a4a2b5cf0907c63c1a2aac899113a0852275c0370691138610a844f0d221f821f6c68f07d912b606580cd0bb60e9224dc93d111e1f2c256821488872a5c4af86dd0bad0fb644d89510b7d0b7e52a849a853310dc44d85be845b0af41a9420b850210fa102cd110fa2344a0eac34d15e60d2a099c3f91071049e49e86be80b313e41424047808e01640684125815a02bc109411f883e2a9204ec5590ab6151c2aa853b0b7a16e42d9809d023e30640928127152e17841848dc919fa2a4c4e889cf16a6025404b8db5026639146938cd51be617e43d8823f05de028433588270676338433781d515260a3428c8053047612141b5889b14aa024421b884b11c9075665681d51d2a226c52a8a2f0ed204f4253824f04922a4464c86c50bde1ba467385f7196a16a433b87a319e60a8475384a919be342433d8cf11a3e1a046828d330ba20c8c6e08dd51bd637fc342820518521a3c4a8880f0daa13ac32f851b0ad5081665684bf1c5e349c66a8df30bca347469782f1060236f46e88de71bfa385434d85430d461a9c16f8e111c52081466a820b1a4e08b409e8c98845b12fc7178f071be632b42f786551c723934244881b1d363ab475e85ad092e116c3dc84830bd63b242cf420b827a2a42102ce3d1d8239447588335040306cc74f41d5861211fc27c85af106d049e0928db50ab214ec04e8133183238bc11a85bd1c8a349c2d985b90a8e3c1c2ad8cd51be6155409381351525049e65681270d2a1a3c3498691180630a435a821505de1ec417f88210cd6209c6e48cb519c20c242f08ccb0cde337c67a8cf11a1619d438387691436188c3ed8ce7096a2a4c67e833b1a7a129c12782490baa17942e786c50542346c3238d330cf634bc2d385d10d020bc432483230602192c6e08dbd1baa37446f58de71bfe37f43428e151c221a6c71485431c7a394419a81b30d4a2a5c25f8ea70d4e07542538db503062a4464c8ec90bde195471c8e4d0912206c7508eb11d82169424b845b0f72120c2f5859f1d7a3ab474d8e9d1d2a0ccc45186570846381419741d58c320a4c42386330a3613a2093cc19180a0bbc092811f013a16cc2dc85bd0ab214ec2aa85470ab6075450d8a2108861da425a8623045a134c27084dd05323b2454b8a93026a32b41168183193216a43748769094e17dc67e8ce70c4619ac1528db5026638bc7228d271e0e33546f989cf13a212fc6e485e10676049c10282010cbe10dc288836901da082a093c12706760b2c41585110fca03b4156821707da1f32093c931084a0a1401e8217058638147538e1b024d110e5488279048507562f98443055a09f40428087152a223c121872f0fe21fe44088a97139e274423c82e507b607542854707846a20a454b422d8dd2188c0998a97139e27443fb87e5100a204432f83f113e6181c116893f0e0d197e49882e50cbd1fde3b487d7055a1fc43fc8085152a0fc417289fd0ad5110e3f987f704872a440c184f4824b027429d8559048604940998143027a03cc54889f5132e110c4164125824a223c54a8423010a0f62415c80507e11fd63fa89f10c0d049609285bd0486156429d809d10a6156c4158a39146e1afc15685f2905728bc426413b810e04ea121c95f152d049634882350d26085443085590a760274092882b12ce18fc1214853943e2884429883f0d26049422788610c7e090a429c93d0d7e07a241fc4ad125a218c227482d85960f723dbc0850a1d1c1e54a83dd0586085a362c4f30a561eec20f842d089104ce51b81328cbf109454a808507b118de57983d88bd3146432e45e78d261a4410a45dd810a021c32f44a1820e2b3c08441e9884a24f41ec41b18d261eda0a0c0f31329047e08f895f152d04fe19f836c82770244179411f823e1a4c11a8691042a090c54b8a550149049634982350d220854165883507b9)))) (q (q (ReplayFast.packedGroup 6 0x37446f38dfd1c1e388c71c878d09123ac435685e50c8e169c324864b0c9e195c74e8ead1d86169424b845b0f1e120c2f5859f088712fc75e40df9bba377c06f8380886728dc4244361907e1de42f342f99632182a177c7f10ff22a9a0bcc969052905de212893d0ead05a60bb880c81d71ce439e83f080c7018c54b406b80d62132074c07f01b9018e54c855907362a5407480eb14aa018c0b4816d06c21b1c0b6816909da210c221406380c62a642ac801700220f2444f839b152a02ec07480eb000205e428084ed146e0d7c0bd82ef0b6105e61cd8a95146e0e6c44f8a910dd203a405d817900c6156407584ed06be16c42a0856110860be21b0c50309f214043fe8a9085df1a4c3e54179913e00040bc815b02f505e654c84f9097e3a54281836119ce2a4437485ef193205e42f08dc90a82158444f839b152a039c07484330e761ff411b833b12b6210c75382f91b6a0bba219c95f06c22a44374817914aa018c02a87a3002e00441e4889f07362a5405d80e900020ea42f3817b145e25ac3e587d706762034021817703ca0d3a177c6a50f4632b416d856119aa338433782a9196a332466f8cf50cea33bc68585cf0cf23b242ac801700220f2444f8df50ad60e6c54a85df1c3638147228001152633f42538d051a3634d42e883230d02122c34b88550d4e206c6ea8deb1bfe384c7138e3d113a08047588ec10b4a125c22d878f090617ac2cf8ebd1d5a3a6c3c68e391c46383c6fe8de71ba236f417886450bca179c2548c0505de16a21b0c39b152a29544af88d282f3153c2a0856107362a544af8a5511a62a4c12584b5013608fa031c54f0a8215841cd8063152e2a4c125895f14aa05e454a88d30969065e06580cd069105e6050809b047d018e07380e900c60cec1b5836d02f2065c54b42f995222a5449e8a9714aa28dc4af89f50a1e20f404384a311f20f1c4b986210c1e154c35e80f30559065e44f839b152a000451b817b889e21220bcc6a5152e295421b88431d4e17846e487a3195a3b2454c856119aa156400b80110792227c6fa856b07362a542ef8e1b1c0a391407480eb002a05e421b8a99002e00441e4889f073602ec07484cb126505e6272895f115e140c2808e951522326451b84bf0bde1bac15482db196a3384664866f19be33d433a8361127a30646da819702f205ec49541978b22186c1e386390f2a23ac4008c29032e30fc2fc82ff19fa344c6788d091a0a14a468d8d1f0c8a34d433c82f105f219ec46e8dbd0d0237546e8848b1bd6379c34b8dff1bfa21547098e0f0d4e389c7118e3d1c7222743c682011d363ac47568ec10ed90d861b081790f210d8654886eb152a28dc54b8a550b22186c1b084330c71186e54886eb02ce05ac39d861b033e154c3eb884892672a542d8893d10c624d2037c06f0fff01fc3ff479182f624ca31cc4430dba1b1c3c8863892e71cec3d486dd108a18e24b7c5011521018e1cd8a95146e227c00080630bce1a44349877902662a5a031c54f0a821584000896f089e1da437a806292df227c1cd8a95146e212454b496b9526153c2a0856100fe01bc3ff47a395261a9454c855901d603a436b80e7002e00441e4839b152a000444f856112d625bc2808c9905520a9466a8ce10cde13e45488e951b6a30147648df50ad6177c70d8e051c8a178454b8d2714aa257c25f88d319ce33f42538cf30cee34241508d1f1b9219ec69986810ba2122c40d86971baa21546f58dff1c26389c71e889d04021aa417787a319be33bc6828d1b1a5e0bc46de8dd11bce37f47078e231c721e3474d8eb31d82169424b845b0f1e120c2f5859f1d7a3ab47534971867611924b7ca9900a6146414c836492d71a44349844f152e28dc0994969849e09245524965811a01924aec2810fd1256e1b78ac106d51db675e85a50b3e1db2177cc1905dd1db624b876c92b3045442649578852047a4a9c4cd05291a9669e82811a750a9635282a5129232d2152c2a51999252665f8cc115ce32b24a3c99516a6265a053c21b014e08724a2c08504f2086c10ccae90431248e20981e4881f102c20c840f154907a649e842503d203ec1ea491f89f20afc1a4491d90c6052a3afca9b06821d7a48cc1850069245621180410b990036092800c8d1726645a0899c8883110454d46878d0e1a2c10a491380a610c41b2491191ca2d24473490f842e1334041806180d620dc03080aa921b384c7608e271d6238f444e82009217326c2e38a911992332c0e68cad0b51038641880e10c7d2426450840892071e3447ec5df1c7123c654887370d72182a476c44b06c9238e042821a9007105455247fd946e1b7440187fb0d721ff2470c89b12a224aa46fc825042d19d633a8d0919f91fae49e888f126d1a8e05987e28a8714ac3f541b38a8606ca2ccc59903650c062cc86a285e30bc418042db85b63332352c2a5199d06ce0d986a4891306cc7504331891238d4727432386461ddc1988dc691bb0c8c6e1481b86463702244c48910350cd67298334834f010c0d348438a362a62413c843104d1a16010868491b7045c09280d88b87058c2e148d3911e11b22f4c5e915311b2654a858d0d91234652a8a968d1b1bac3464035815e00d2360c7670c9a1b02371ca9b146e257c512465d8cba2a62361c3150d850a7654c83110dc50036006829c90f3) (q (ReplayFast.packedGroup 6 0x137c2c0890e94ef0cec10b82d906d90c762bf831c8ee73a9c54b8e95097e1dca50cc4a90ba928064a084230a15191e0b68a008a5314a4253864693033a9c54b84bf13021a9c74a8a18945318b439446a59d823af42d2859f0d4927e675e84838b4a120a31ac845107618d2485c90b13d51e666f489f88bd71e645144483892e167c22d85eb05fa120c176425f94ee169a12dcd111a26097c12d833a94f312247584a77949e191a265c4a9099529d66da8dc90bc22812539cdd114d129c654984a71a3529be2ad853b043527fe3dd87c8861b010420b830d13fd1c3669985d08b6b3ae425c8eba861b1c3418644158b6a105413d47c582921f124ffc04113fd29b666489ea94d70dcc41147b9913a38e4100878d0f7129a66f389f894cf01fc19d41e593fe07941a4438d871a25a2532c5a9095129860fb81f904250ffe21b83ff12691a86713845b1c7a0bf444e82ed04021a842414a5f90360bc4319411f8f9e047c5094a5b883e284a181c3730605294e44e8e3914a5296610e8ad5043d295e2548cf094a71e342dd4a4f89521792524c5eb090529166df8dd0947717944d94a2b9bce28a64fc8e0e8f831f044fc4a27997e33040ef82370e892896711884a944734bc1784615895233c4682407580ea1852510c4cd044900fe01f83790699287644e86a7143308047588ec10bf316943df440d860e103213dc27b0bf1285e3cc89f894270d4455e834e8ee71a9c1008773066d283639b86b90c1d013602680af0d85282e145810a94131eec0324031806e00c248ec0b30d1e043c1d28197013d1b0613f84290bf1199e314891c8c97199c3604419901e172459b87e485470a8c2f0864a84e310641384a078b2a15d43214a058c92192a501c831111928060b383c70cc2123a4ffc417069127861d2810e84df34441378d1293bf2044301432f865e177c32b49cd811a085a4e5ca490bfd067e15882270c56067a3d3c24d0f4d271e42284a48d6f2a4439b86b70c8126e654b86c713c211c2464c9df0c69214e65688528f3337246da85e10f31214e4108852897712ec10a46a5892e17ac352461983ee1862219c8870865214e25487b50b451f066e48dbf1ba21f023d6c249048904de0aa81368e9b20ec4dc47458e8a1d34113426b9a2209ac68947a7811a091230cc13d0c311e3e2ca87ac8eef0d7c08446bf85c2084a352c45b09061e3a221ca971d4e3ab422146658cca120a091c349069a048c46446838a2e1f3a2b8ca9b0ae2165432145778ae215dc55246339396273434145bb939a1afa265c9cd1396132a2d1c9c70c66214a199c9cd0f4d0abe4e58633138e1a941998777055e16ec2d18e488f7327343dc42ff8c66271c17f47ef938e18cc3f74337939a0cda325c9cb0c95168631989c70b411a264e586888917272c24541878c66061a17dc9cb0c66271c35282fa854718cc4e382a28a5318cc4e385288a6718cc4e38532865f272c4e386330d4a0cba410c6331041207e31989c7103d207631989c710390bde31982f6853718cc14d44a9938e12a2339c9c70ce5002e4e3800b19c633e232ac9cb138e18cc352865488b7273422d4483939a120a4fcc9cb1bf927c64e38ce093d7271c66f49e9939637fa4f3c1490afe12024f2ca9b0ada2bb42b24459952e1b1c4ea8470881b103422c49e3882e1d5a3dfc9cd0cd21efa4eec4a719f5276e16585b08cdf19bc4ecca37010a2a52322c64505e1231e54d8a39118d040e0a186ea8147040c051821693a720f44594137826e18624e6ca971e0e298c78449cb9be6227c6fa49c99a16173a137c25f152509ae137826b042d271e66a81f519ad1b5e54c85010dad20665498cfd1a1220620fac1f515250dee6ee837b1bbd271626685e2938700fc1bc81d4938300fc14249bf84023ac24dec043069126ee1ed84a289d7108c27549b993a6267a4dbc42313551c6e0c2871a9367191c2d349b18b3a016610b803d00b126be1648350935700f41a941d193a6217a0e1c1c303a202924d3cd1104b6344a4cccce7094e33bc38347c58afe08820e9c1490f8907160e281d301491f1613c87c492ff18cc61487b105ed239e4748b4f11cd0a7654c84510b7a0a7231fc2150aaa18fa4bac51906120d9209ac143026925ce26682448d8b1b14319cc03016630120e5ccf11a0a18ca0e0c1c1039602924b7c81b1ba925ae3dd810e92670b34175867091d71d943b3821482df2a5c0b788450149099619d82650f9d22de0a3821c82df2a5c0b5816f0db922ce54a893d09451a36431868c915f1404273447188e22d142eb484d8312062c1e44803830a060c1e4440d881a200a421c7690be520061788d1b1a5d01de03b82168ffb1ff430042f18d4a0bc22d3c6a50b4d174635285d08cf31a9433c42a18d4a0a82151c6a505451ff659c85fe8f4715342ff47918bda13e427746bf9d4e2a5c2448eb10d5a0cdc25f8ec08af315e413846839b7a375c3b6867d1bfe1a0c70986971c4e215471e86a7113a1afc19b476d9bae1f0a3adca9b11361802375c58d043519be2a68a39043518ee1f1863a8ad7140c27c858e8aa715ac5a985528c7332fc3ad8cc08c67129c68d461b95321ba44b78724835305fc0d4860a8bf315ec138456b916e22cc4ca4553916e22cc4cb450f952e18cc5a9863a89971a947538a970baa346c69782f11b7a) (ReplayFast.packedGroup 6 0x299a01cca990a322a4454c840d0b8a11a401c8a93005e33f46938cad06423b242808e1b061a2a5c52a816f082900e6190840d1a4e177c2f08dc91b6a326c15482a50016339c67986751526129c67e8d091a3e19ec3408a91005e2a6401c8e05091614646568273103637546f589f10d3632d477a84511d2a3b241e58e1b1c4d0f2e71e83010ee60cd471c86c50b5227ac4cc8a231b7a37445348e0f1c36388a139ca93094e326c15482a519ce33cc67e8d091a3e349c386403983e6140401f85170a1a0f2c2908a13069209ec139868300721654369452183e629ec1b983cb104510360178a9115320c8428085270dae10346568ec9061a132e54b895f14aa05bc5498cfd1a4e386c20acce7094e2a4428083e50bbe326c15482a5001633cc33a8db508b637242f086811a12347c386881b1baa37ac34486971c8a32d45488e0513e2389c71e889d0b3216c436283730b52289c4f58cef099510360178a9915220c8436b8cad1a4e140427281850a4e3b242ef8a9319fa07cc3af8e1b1c0a36d42538c9b05520a946738cf31a12347c386881b03e6243477a8cb5001619d422d8a910a02372428685170bc237543408deb091627c434b8e271c7a14847228415100610342b286c503c615fc2d48a6d09523a544cc85e50602288c4d987731b7a16ac53a833514d238443cf45218bc236d42538c9b05520a946738cf31a12347c386881b1b9237546f589f11c4e38f4005867508b61a042458697196a22742cc85bb0f1a38e47118e0f14d237446de8a23133227ac36285a889b71d043a18aa689ab0c1c42d4449853616a2214cdd5084337ac4f8437b9c36193a155c9d5088906b62bd8429112d053e2c08085043d04b62ba87ba805f00bc096876908662a5a096ca990b7a2a4426d802f025a05dc0678a96825b2a4454c84db152616cc26484dd029e1d5c2d8841f025a099429040cf88660d8443088470b8500be54c85bd152e1a5449e802f019e24b449887cb10c2118410a864d0556236445d402f99361b142e38a990b7a1a5449e8cfd1526349c7648e450b66132426e84db029e0aa41528ce7094e33cc6848d1f0e1a06b454c8d271526129c67e8c9b05520a946738cf31a12347c3868c190d8a171c2de868f12fe27ac54887b11852168c0e58a2311ba17944d98dbf0eda002c33b83231bae19f43448a97097e3a9c77a8ec91c8a16cc26a84c909ba053c6e4850d1ba200bc74a842106f62832210c5df0d36215435386af05fa0bb433285a51d823ac4100889d1c7a386c71341ad925a1f2c4308dc90a1a146465685a913d6266451188dd1baa1f0c2538c9b05520a946738cf31a12347c38686c50b8e16a44f589991446237400586770646375433e86891d4e2a5c70d85df0d2e1082067c6930d221b9c23085e710c2280a017c1f3152209e40a489e70afe1f140d6802f043625a426680a3019e031c21684488843177c0f98a9104f2010427a81491d2a2154210889d1c7a389c4f88e05084602142c0835304ca087a34acef51532349c64d82a9029e16cc26d84c90b6204b45498a910eae107c34a83e51c0a01042de81771d92391426e851906ba0d7c1b98cad123a32d44988c190d8a16a44f585e11b9236d464d82a9054a33d440c870d103637546f589f119fa002c33b845b0d02122c54b84bf1d4e2a442ef89510d3630a43d885a30396288c6de8dd114d2383c7148e3d113a06cc35386af05fa0bb433285a51d823ac4244878d1c72386c71145318ca6240a290c5b11522010413c809f152607cc096814f067601fc10f8531011a14821bdc37b14d11126080844894bf01240334a5b99ce33bc2ea8a7094a738a471e41e3997e078c66049f9846a179a459cead13f1207e67385331366277440f4631927a22cc58e863093d30234250482784ca296c4b4439185120e360ee82a684cb25a41c8838c84c7099413187ce8e8b32fc3a28cc08f73383c3dc400d8026005400640e190c20594070467982ba058c41343238cf20c8a150c2a1064519ee33c867a88b70a8433d42fd88b60bf217ac45b05e91a264f48688941b27a470a49f193d2384a16dc2db13e10a9615289f08ba334d42e849eb999627aa1b1c3631525197e27e865e82f7226c0bd4a0b94fa2a6a503ca0d152124365038a9a8d0b10dc0298368853310c414c4623803e1a122e1c15d0b85141e0fa8622882b141c20a4031815e00c2238c471152d069e07981a68b4f243454940a38126028a0e5c1cb152514a629485a693c31e343298e3890bb383c7148e3d0ca6294a2b6c7bb14162a921b1ccfd1032072c6998d2f0ba2297a18bc11710b907ee21880b1153607f40fd8aed07920c5c109856d127a189c2a6849106c60b6411c89e09507023c109462983f201e410d414b8c52052a540c0790a4929fe2bf8564943b38f470d8e2688433a5425f82010d4e3ac421047d18fa228124efc2d90c4d01d60448074903f207c2d347b99c7a388c3dc45f990aa38f450e4421897e0cdc7608ef50bf1106e52e89de879710842c083cb083625a452c4981952e0cdc77a8980921b33f40e5438d871a133231ace1b1c4516861e386dd0c6a089a19bc44f0865096e2f08db5069a096c6e48d1b0d0234d424585d10d2e206c42a8dd50d4e37ac19b89e912190bc62d082f094fb15f41a089e488af15fc22b856494f7))) (q (q (ReplayFast.packedGroup 6 0x154a29bca9303e60134165824b02b223442158537011e2a5c2bd87fb16a628dc4698295132e18664fb84ec8c23014c1d28217021600f419f84250f91149612585248c0f03b407b895a8b87219c2ad85470ab21d540ac809d15260c2428c8a81009a0cec10985538152256a29ec6f1093111d628c880b0af212620c6ca970aa611d40c686f10bd106362a985c30ab614ec2a3888f031911d637482cb0ff6273c4e8895f146e1a3c44786d508ea286c29e83db12aa20544fe86028b131bf437c89968a7b273c4e8868f126225344aa847905de14f20c6ca930d1e14641f689511262197415f82c5084a062c0c4821300f206343b4858905021f94409815900b2006404584d68b1310942ce882500b106362128a930d9613040c685888b87154c1848519093213b457a8a970de20b2c2dd87fa88eb1a3c36a888f0fc61f8451787f9102a11d44a682e48b771a3c4e789d10daa223c4a882e513fa11ba2c4c159136115ee15f87910af3062410945538b7a0c6c20b85530aba088a2a9c4170b7a0c6c28c8499109a088a29ec9f30c0d14960a384b480a3014436c452188a213b228dc7690fe6132a27ac5fd16ae17ea265c7e316461fa2263cd1b0ba110a640d842887971b141e544918a362a6222ccc1912fd10566f58688881b3acc32c86a48797171c5364363952209e427a43259d2a27c4713869d10aa1ee217ecdc90bc229ca176c3c70e960b72139c2790f6509c62c48270845f0bf417641fb874a04420f2cef513ca15fc3b941ad99fa0bc20d1c71b09c900e671c8334806b27b44e7899e805f2a6428c802f1532068c57f803508260e5c1114035953200d4548802f1526068c01c893d0eba021c54b84610e1212bc523875915fe146c0f2825b0e4e0854115866709221b7422c86c70b8a257c1928183100606b40fd85630a4a1afc31d42238162216a0d6c80f1451068e548802f153200e45498035152e068c0678aff044611a40d642238b0227941cd839d0e3616040f98643148e20f42ee8279035a04f4117861883472bfc5238a97127a146c384875d0f36068c2e2845904461242117c22f0449088e23084af03ca096c13941a3927a1d74384883d0c62291c54b81a315c21c9423084af03ca24d412d821511aa052c24886c711ae143a0d1c4b30ec2140c2a9411f91ba375201aca91153200d45498039005e047a0cace3b0669047e57f85170a1a07cc13c883d0162246421883a3023e28dc2ee83cb0aea04b42a0840f04920a2411182a7032a068a08fc43115fe246405885170a1a07cc13c883d121a10344018a81023e231420785dd025a09241448362881b140425941a3834612ca1e5c1f310a229641e48249049e103a1d1c1f308d2144c1e48a8086c7088c0ca82a6806b2a4c0f98a99152e00e40178a9115fe00d4042858110a2033c0d6c58103e624641a08a81118900d601c8a97152200bc54c80cf15fe145c2868a9303e609e441e836300722a5c548802f1532033c57f85170a1a2a4c0f9854d006a2b8426c890d081a01fc0f98279008206b41e587bb096a05140ca833b082a0d4a1b1c5dd13a6148c47d87ff06c62b8426c840d121a15ec096804107960cec1118353032a10521b1c36315222a6401780350a7a1404259436395322bfc5498a9103e609e454b8039107a146c0178a81023e17744e9852311f61ffc1b181850306136410985630c4e0b841f182d90a1e085c36383a2882b107c5528289054d10360f98a910796296201aca9915fe145c2868a93152207cc0178035081a131c289807907962962206ca910a0212ca1e5c279008206b41328353083e25a21d1c003078d0d8e54880350a26140425940cf927a033a08fcaff0a9a28dc08f88c509b200d20fec1fd0a490a0e1418578864b1404259430d91f21d8a17fc7270c2104b62bd812c85eb1b9c372821484e71c9c333821483cb258450141dd9b9236fc6e885e114d100e654c830915222a640ee8a9708c2140401c804104b6079204fc09f042d096e34986910bce1b9c0f1c8351119077654c8309153214646568a910a0216c41b985e102ee00e44f18935005e254461487b105fe177c54883e51c0a37246da8c9b05520a940058ce719e619d436285c70b5227ac6778d0b0b9e19ec340848b14b6174440d8dd51bd627c434d817713c624d44a887b11852391413c80411d9214046938a231b7a37445348e0f1c5238f444e859903ca349c2ef8e451832326c54880b312b2077c40f8a7510ba3bd426541ab8166256208fc54d146e159201cc11f152e00e43b4843282eb0bd4192411f99360aa4152800b0d8a171c54c8519195a16a44f58cf50cea047c54b803906422a4c548850109b201041f28e0513c639143ab8ef5097e114474a8ea71d9236d401785df19fa06ac2ef8c9b05520a940058cf50cea2a4428083e51c0a278c7228041152e12fc2288e951d4e13646da865102ea342c2e7867b1a0a386c12d41ab9032280433d88f902ea341470d825a82eb33c4254817507461d1208fc039023e1da42198a96823f00bc5488a990642349c6da8a93094e326c15482a50016149c28084e5030a07cc36b8cfd0cee116c54b84bf1d4e177c70d875f1c0a243477a8cad196a3b242868517061a01042d88279035a209c08f86c51c8a078c2d48a6d095233d41b18e95029215fc0d5822503ba) (ReplayFast.packedGroup 6 0x28f427a4061899a018410b405f80be0acc54b42df84960b7a025c04b06d10b7e1268058850f0a1c3d642d78d1e254425787ea85a7283435042d194460b3e6de876d1bae27c433e8e270d121a7c2fc42ad84320ab215ac08f01550ace54d888705bd0a5e552896904ea087a145c81300c909b6409895c84d3217c4e886c284a7094c3e7418d8c32291c35e8946826b1da421940f592a21a3c2df40ab831615e202fc30900be114415f80ab024a06242f440ab8156017c15f804d14c21144162857f00a6063409a805f057e013453080f50a8a09a45408a92826b0c2c09a805d052d04d615f804d14c211441098135152509a615f804d14c211441098135152503de1368269042d03d602f84510a322bd427640bb8f762a94145806480bf0c2428c80ab00a603dc31880f511260ef405d82b3059e0eac16882d7056a16f41d3805f00ba15142ab8296856b14640298631009a02ec15a8371065213b4289805d09420a3454940f7815603d4449843101ee15142ab82d300be017402985190c0e0a5a169c3bd017614641d383ad05a6181c15942e78d66182207bc0f5077a02ec029851901ee181c173846481ef02ac2188e4518520a6c33582a500161ec460c8187048a33d433a8d270bc2177c70d80f5077a381444980bb1d2a063477a80f7064e0cac19682b31b6a3724167845b0d020eac24583a70d2e017c42a86cf19321fbc6788d0b0b9e1c3440d8dd51bd627c47138e3d113a3b243b94297952620e42498117099903d618480f4848b170c3de8a6c827315d4360830a81eb0a5c0558a9303e62a04146804d161e014c28c80f50a32181c549828d009a2c3c059857b09aa02a436f8213027206241d28217007a13a419c87c881eb03d421b868506ca1b4c05486d681eb14643038a93051a07cc02685bd110616cc58785b900a624c42df84250d9602a436f8213012a04e430886d3090a10b407a823b048a165412484cd007a150a36bc6df0272084a369c35713d20cea308c28d0af61842365c5190c0e2a4c14681f30b6616e4029897506d610b4195837706f225a436580f509ae10ac2ca833b0f9e01fc13a85cc8d972a4c146857b09ab2a4c14681f30b6616e4029851906d625c419384d50b2a05620e7c263039e1f3a34acec90b49180e4e787f10fb21f6c24e89ad134a23bc30182dc852f0a5c026851303f22a0454942978612014c28c8297015a1b2c19484ec852f01340c6829707c6014c28c8695065213b234ac5190d0a11940548695002611d2365c465015211d2360c59515251a5622580a91222084c048807183f201c226ac32b06ee27fa17ac6930d220bd2173c2b505660b3c173406180fe0182071cec9093218cc0c08695144502d613a81ce81571b0423480ab01c602d42de841700a20f2426a46c38e2a27cc38a8a41132d1b0628c80ab063616f420b8499109a088a35fc66b054a3b242d78773193222742e18e3d19ea2064713870d085102ae549828d01551a564cc8c990b8502ae441830901561a540558b0f0a321784228818d12a21a3c2df8db51a4e19447228ef51d9216bc64c8a93094e1b1433582a5001633f433b845b0b8633d440c870d103619fc2ef8e1b1d2a37246ea8deb0d121a5c42a8773113a38f471389f11c0a0ef45404695809a144a31dc2ef0e2516be0c088ae81570c2405540d38502034a068c2810b9902ae0c68a9303e602ac0688e0512a21a3c2df8db5094e33f4362866b054a002c33b829f1932170c67a88190cf617847228ef50b5e146457a84ec8b5f386c31d8a968aa709d406e41bb88960daa094c8e5094a23ec2d740d1879e0ef42b240ab92a21a3c2df8931084a014c2dc85b30156006400d801d06f200f402c834b0a0613cc0688a9681572a5c02980ab0046008407689708157254434785bf1262014c722818d015503461bc803d003600640018a9303e60b2c32386dd01a2123c09483e3044a1292094c091152620e411d8969025206ec0334225889625c2068c8ad078e1ae44ca40ab952607cc2668ea71b6a129c67e86c50cd60a9400586771a4e116c2f085190f8e32642e18cf510321c3440d867f1d92177c70d84251dea37246ea8deb0d121a5c1128a93099a16cc2dc81f30afe04d415f85e90316084c03c85530b2a15141f180d108ca1c2c22584a511ca23ec048842b015601c2112ce95097e215435386af045e19942d28ec11d62080444e8e3d1c4e27c470284b1078a123c048842b0ffe085a055c217017e02aa068c32b0f9e09d4068822502421a52352c7f311d61f8a34ac147042d19666e48dd48ca307cc549464d99de1c1c511429f8a020a7a31dcea71d2a177c25f8d270c75190e27e86c08c771c3440d867f09161a5c42a86a71d2a177c75384bf1d921abc11786650b4a3b047588201113a38f471389f11bd637246ea45c38b8e17bc53641cf839e0a9a2a9c30b00ba135a0c6c18d01c62a4c029855f08d215740928a810d86144a29bc3f9111907ee49e84af07fd06362e1855301661a4c184818d00a61464549828d0af614dc19d8685146e2a5c52a817b1212024430381fa8c6303b407b83708af704544b245538b860634433888f0612014c28c8a930aa6045404687ff0f16042447d843711de112c4ad832909d9154e28c83090c0e14640c6830910ce14dc30883090a3202b427684750652)) (q (ReplayFast.packedGroup 6 0x96c35986ed046a1a4434986e715260a34059857b009a014c28c864306060fd4048808f04d2144c47c88f511ee23cc30c829f0b1e273c0d487f90fe20bbc1f88a5d0c0502d625284a1011a0e542de85b90b6602f43428377067609940ac859501690e56549828d03e6220c28c8643072a1a14296c37706f20dcc19d84cd02b216542cd80b58f9e1eec05a4395809a0f7c1ca44a5886e10c405e449795260a340298269080a0454046843702110b4674a893d02ee36d464c881b0fde072c76482d087eb02cc549828d03e6220c029805f0942124c21b83f5085a10d408c8935127a0cb4360848f849e0902134ca9303e61464134446f93f60bba1efc013002e1842181c41706050e5605e87ed06070f2411142d3882e213411140f786e60de407b41698b020214211834107bd01463748051051e36d4362866b054a002c02f868f1106254449881771932170c67a867502d2171454b88190cf62c3c693870d103612fc753893f127239142ef8e1b1d2a1b2c7648a2305a622ac45684b110be18cc77a86d508f227f423742d382d22a5c25f8ea71d2a014472285df1c360a3c6da86c50cd60a94005805f0d1e220c4a8893102ee32642e18cf50cea171440c867b0bc2349c386881b0cfe1b2c5118dbd0eda1a2434b88550d4e24e4764893f05fa1a8450686bf1c4e381471e8e0f113a388c1008e391d621e347608e9b116505a602886c50cd60a94005805f0d1e220c4a8893102ee32642e18cf50cea0a3c6da8e450bbe386c2f08d2708b62a5c0b4815702c6192c444833709622a4c67e88191dea26643868a23103636f433f876d09163b2417e832482d31ba42f0805100be1a3c4418951126205dc24b8a97051e10941898a9302d202446da86c50cd60a940058c990b8633d433a8d2708b62064386881b0cfe16cc2dc893f1272194472285df1c363b2416988fb115622b4258848b0b76288c6de876d05fa0c9477a895f026a1b542a3853b0ff611e441c89d7102a1334126852d06061f9404e85b1068e0b6414085890a06010c01b82130d9e18a2169c05112a21a3c441893100be05dc54b8ec90bc20a3c6da86c50cd60a940058c990b8633d433a8d2708b62064386881b0cfe12fc72285df1c363a5432c8deb0d121a5c42a839512be3bd416943958bbe014472288830d1e25441478db50d8a24c449c893f00be05dc64c8497152e02f421283131d92170c2dc85b31a4e19ac1528cf510321c3440d800b0cea116c2f0867f152605a4048848f0cb237ac74a8e1b0d121a5c42a86a10ca21b2c5118dbd05fa1afc70283251dea04d452a85590a8e12941ca82e1107208ac126852d013a16c41a382130ad601e403880f3018629ba367c0f30c1d0b4e69385c30bbe386c2dd8ea714461a9c6de86af05fa0b4a350c6cf1dea295436a84a50d4211e2367c4bf1a4e170c70d8e950b76288c6de82fd141a389c71e889d04021aa4357822f0cca16947608eb11d4d1b2e2e185ba8d7f230445f885e891f33f45498d271b6a056c0b286b312c61a944cc8a231b7a1db434482fd1d2a177c70d869710aa0cdc77a8a0d064a389c7028e3d118220ac45f889d10be26020b4c28f1b6a1b1433582a5001632642e18cf50cea349c22d88190e1a206c33f868f11062544498848f0962122c3748883091e1a3c4a88931096222ac1478db51a4e1b1464c85c30cd60a9467a88190e1a206c67e8a93001619d422d893f017a39142ef8e1b0b763b245118169097e349c2ef8e1b1d2a056c0b283370d4a3bd44cc8a23059e3a9a0b4cdbd0eda0bf435f8d271932170c2ef8e1b139e16ec5118dbd05fa0c9477a8a5508061a840b446bf864a1fec77a46a1934611ba2ddccfd152610644cc449780a20a3c6da86c50cd60a94005805f0d1e220c4a8893102ee32642e18cf50cea2a5c40c867b0a32194472285df1c36178474a849910160624693870d103619fc24b895f0cb23bd43af8dc91bd63814344869710aa1afa24bc051051e36d4362866b054a002c02f868f1106254449881771932170c67a8675152e206433d85e10a3214f4693870d103619fc7648a9319fa12fc72285df1c363a543508a37026a266451186591b7a37ac17e8689141a1a5c71388551c7a227410086a91d4e3ac476085a5092e08bc524859f1d7a3ab474d878d1c72388c7078e05117e16ec42f46a180a20a3c6da86c50cd60a94005805f0d1e220c4a8893102ee32642e18cf50cea206433d85e10a32349c386881b0cfe12640c4880b0ca239142ef8e1b1d2a3bd43af8e0509161a5c42a8dc90d7d18c652e82ee80a316f420b80510c6211a41e482228c6314642de841709322134111461188d211d22fcc4cd070625a22bcc2e107c623ba208c9190425038e253866b054a339c6798d091a3e1c3440d8ef5001619d422d85191016126407181890ebe3812147c88301e909a620284370d0a25d419d844b11ce0f8c0ac41218d7227542c7408b952607cc04588390b361654552828f04ea0a1c09081b7054d098e3618a3f04d105a6202840911ee23cc16e821505de10440b440f781ee098a26ac883147e23dc4e944858b3610d417141e392c2078a11dc05d047511ae36285c2855b0a0415643ad8e76183a1d5c2ef0c810e9e225891286e30f1c4e3822686731b744ce874d08d50cb63e7852b06a10ca654d8769064f) (ReplayFast.packedGroup 6 0x1a4434986e7152d051e397833f036e204c2508a9303e6051c2f1418d8d461fa4304881310da0ffc0bb823a82a7054c2bf8281039e07cc54941538fc605fc30486910d26010c1a482c10b96108c31284f1033610e4166414784660c2a090c1110b7a00342bf805f09960a043288a93051e0392088c00d08a2146427c84ec821700342bf845100be1464090850313ea186427485b90b6616c407b810b0a320484006845102a61862085c053031a1a8c3f488130356073c25a8275032e11dc0a387cf021608f4088418d8afe0a040e781f3152504860c6800d08a21464090865c831b10cc54b4121831a16cc2dc812100a600342bf845100be134c0d486a30fd2204c0d58245031a04840d487e311061a443f488130d4606040298519127a074411d424580a216c40e780f706ea09d40cb84b5154a042c0888477028e08f61ab833b00d2022421d8245015508ee0068451110606ac029857f0a320c2c1f18a930a4a2a042bd833b12e202ac0dd868505b223941d28091092507460bb83ff03f621b417341cb92d22a4a0d5c1f3152506a60c684d30b6616e4006857f00be0a040d481cf031a04842de8883127a06a414085b300a614640e58545152e06dc0d58a93016a0a340dd884f05ea039c24e80ab052608ea0e5c8830502014c006857f08a2017c28c830b07c62a4c1468525150202ac31382e105b21b4c1d280610d0a00f42df88e500ce02cc0e541cf8b6203dc25a85e3028e299a0dbc18900a61464397833f102606dc1b241cb8122159a0dbc17701ce04920d4c1f31525063600684510a3213e42764177820e0d9402e80e701550566057861282a716f402f800d0afe132c140865115260a3c0724121899600342bf805f050204842de865115260a3c0724121801a114428c84f909d9039629284f90b620de41b9806081c720ec0e8400d801a0acc54b40bb89161a5a028c4f306ee16c2006c0bd00a20034549843700a60a3425082e9011a02d2006c00d00a22a4c1468883009a014c02f80bb161e119c23485130746190c092808f0b7e24c424984a10272109408c811b086a0cb205dc00d1526129c0288c29053619ac152800b19fa19dc14681f3152e12fc69388830f62014c2ef8e1b1d2a017c28c80e30b7a16e42d98e450b7e24c46da842502ee306422d8c990fde170c0e58cf510321744511881b017623ec25887ff016a06ec2d88ec909e6039404884a11d4e10b416789691dea151c41c40e5897e177c70d8e9508063bd41678ea6817716cc2dc8a93051a07cc02984970122128409c842d065a054c1248287017620e40af81250a8a15e2071c05115260a340f980530a32038c04884a1027210b421a812104ea046412482a7050e06dc24c40e380a230a414d866b054a0a7c64c85c319ea206454984a7001633f433b8d270e1a0c8c321800d152e220c3d880530bc2146424b88fb0ffe038c14681f300a6146421880b1074e0b4c0858911080613bc08c83e3121a10bc32f40e39c8a16fc4988db5096222ac60c881b031a1fbc33f8ce71332122c2f28a23136636f42d5876d14d2038c2588a9311f61ffc32180530bbe386c28c81a9086a10b4549828d03e60ddc19d826502b210ac2ca80e5154a09d40e741a98376100c77a8ec90649038e05a8368817b16cc32140b595260a340f9852c801b02d40288a93051a2a5c441805300be14640598921123600342dc8b0f0b6602f404884a1092604e4071842d0232047405d852b0f9e091c26881bb0b6223bc3e389f505ea21a44368a5d149a1acc11e82ef0c1102f60068b0f152e014434886930dce02d44908a931106013428c849711f223d447b88f301c6023c0d480511526038c047800d0b662c3c2dc8a970d221a4c373828d016615ec05a892103e6220c026805300be146411a8213017a0ddc1ba833b04b62a4c0f9833b06ae09140ac425b82b216542b640bd8dda1f1c05e850313ea16c20d4c5e7000220d420487c701561b7c52e84e901e61b0c281856b0dd21fc40d442458a8a189a071c00d0b662c3c2dc8a9700a21a4434986e7016a24840598a93051a220c029805f0a3212842498139085a04643e7852b037616c426889f505ea1f1c05e400d952e014434886930dce02d448d892101662a4c14681f311060134029805f0a32190c07180910942124c21684350232047409c80bb0f9e14ac0908247037616c428989f505ea21a4436800d0b5e1bb435980bd047a182426a863111dd038e28c8051009a2a5c05a89211d4e1a4434986e701662a4c14681f319fa349c4418c290536014c02f849711f6038c289808f150212842498549086a045c08c84d704820dcc12781bb0cbe16c44fa82f50b5e1bb405e40e39252391434886930dce248425f88830bbe386c74a85190a7a186414f80bd0bce12bc41a88471b6a063420180e282732a4c0f98595091d048629584ec817b04841e388f311ee1acc2c7817f139e1fe43188602816b0144549828d03e6014c28c80b51526129c0288c29053619ac152800b19fa19dc14681f3152e12fc69388830f62013402985df1c36017c28c80b30d26096c2bd8c1902ca08d40c38337048a3bd467a88190e1a0c8c75380bd0b7a16e458785b31c8a0fd4048808f04d2084c47d81691c0a0b4449a83ff0d0a25d4085837706ea039c08c8139154902f60288883152e))))) (q (q (q (ReplayFast.packedGroup 6 0x5416b844f04560b7654985590a8e156c5408213013a0254126823e85af226c16b8a55152d0b5e51b8a2e84e30a7c54b4169884600dc2e6401591360b5c15e8015146e09c400b80110002226c01f8a910ab214ec2ad85bd0b6616e458787690ef61de422787110bce2a4c3e587e5061e0a040428627104a087c044842302d20d3c078803d121d09c65178a55152d005601f8a9105ae0af400b8001002a226c2ac85bd161e0c6417088b5152e02944028811146e0cdc42489d1139e1a4c3eb82e5129609c216bc2bd0ab214ec042842307a90996140821e8113092c1268265071e0e4c10b403f807e15642ad82d7011214ec2ad809d00fe214216bc2d70e362a0454942d78ab600fc2ac803104262a0454942d38a02006400d89c085a3181c1ee80fd01e2256a167c37d12d10b06042885104b90ad613c88e2853f226c42b425d8632104212ac51906121f1a044c769050e2a5a039c08900e500fe2ac853b007e095412e4287947204d212eca9504ba108c54a425d810a0f5212ac03f057a2a52110c62304aa097455241359136212205cc0430b9901de14c8364807f14ec2ad85bd0b6616e4447803f059602a405c82bd057228dc03b8135152d01de03b84f1010e08840208287010e29640e542878a020d2c14341cb883e144428681ca853b02cc3f3422181ee296203bc501128224f4358832b04f201dc03f8285028a08841258a9280ef09e44128a590bee011c03b429785ba26ea01fcb0f0ab216f429d8a970ab600fa067c6cd05fd00fe549888f002e005406781350a020ed44ef803f04f21334030814509690a4e44780cf152d0a1e44780cf152d09ce1408085104a243c211831284e311e4134c9f30221096e7538e9d1d5a110c7618482848b24c445888ee847b0a043f98915152108ee54a863707ad01b654a80930c6e024c03683d683c31b143358cb514da169a0efcec10b4a1efa0eeca9b111e17ea0ebc4130445074661487b11041073e1b38aff06d906de548845f0dd206dc17782f8836f2a44374845f075506ae54a88910e1106a60ef85ef1521067654d8a550eb506361398a9082ef339c5498cfd094e0bea0acc08504f22452094cc1918521ec440f412199ce2a4c67e84a71475044649f882882171b143358cb514da16a42548a5b19ce14cc17889dd0c89041e310880c81cb1c6c28084ee801b0c2400640bf8612003600682b3152d02d62928060811713dc2db827f04e1017e0a485c0801b0034228851900be197203ac143096901c61c5838080bf042c0fa800d08a2017c08384f90b6201c428c80bd016a1d542a284ec80e3041c02f800d09f216c40c4818b08a201d4083805f001a13e42d8810b0de2022c3478071053a0032038c7f30fca205440388130a36114428c888312a224c4276893f0b9616e42d9804315260dcc1bc818103ea11442bf8785099a0c2c304864107c616540f08a970f9e0b7413a81d7017e01c203aca93051a014c05e80b5003e01d43698626817f02fc153408b8d1e13e42d8837306f20dd402881f508a215fc05e80e505022b140cb87e51526204c26685250676022c441895101560b840ac812901220f8c26b40e58afe07d40728a92820f042c28c893d020e224c426828f00a604443b28767152612bc146892d126a02cc21b817682230444083884d03120a3c029893d021607d4006851905021fcc3ed833f0afe04841b280e7152604940d44111820e21340c4818b051e014c1a08e051c36224c69386f10302042c00685190afe04441b280e7024a05dc1468a928223326415482a5051e30a414d85c319ea339c6778d0b0b9e002c33a870d06461ec46e485df1c8a24f40fa8437067e24d405986911d92218460c84af06c22a4c67e87ef033a3bd414684a70a4a26642f2857b144626cc06f88dd1b7e0774340876d141a383c245869b1c4e388c71e8e39113a1e342cc84890666195c4fa864f0fa21822083c93d021600340c6805302221d943b38a93095e0a344418107001a042c088876903ea11442de857f0ac9041e49689350166179c21b810700020ad2088c00d02160634029893d03ea114402f85190afe220c08881b708a215fc49e81f5086e0cfc0598a93051a2a0429280ab13be06ac0ac41b782420ba4549828d1502149425080ab074a0234000821706c20e0c02d8387061615942cd8595046616cc14b8aa5158a0a9a0d5c3a501220192088c431022106360c6828e8353149418b80608223014c0c4818b0b7a088c0888a92831b15fc0fa84510b7a15943bc877b05ad01d603a82128243048417441598c4e0b842f8891107c60c2c0f98a9280eb29840928074822302c4146810f03e6128406480cd0222138a0a9c1590791051e1b4812181de0d92088c233043d01c620288ef01220b8403880aa82170034228810b0de217a2085c00d08a2146432e810b0fe61f8c34881b102221b9c54b41118242017c08884d3021616c43f984cb0fd2204c35185b3152615ec05a412182161fcc52386bd107a27d44d0818102fe24f441e8a4711060c3436e8a9682231464006845109f213b2085c00d08a2146432e810b0222257c54b41118222060402f800d1106134c2d985b9021625f44bd897912ee054c088800d0242220c0c08053021625f44bb8519127a06340068451110625e44bd85dd127a014c2bf8281028e) (q (ReplayFast.packedGroup 6 0x8e42fa406990a601a215bc4f515350abe52a88ee85272a5404283d507b2209407d806084e700b405a4271952e1b3406789830bad09b6718810d0ee1096e0c08a90848b2a5416486c884830af41ea4207822a196a041c083043907ee28081d483d31f9459b87e083c307d43b485231525077605984c2839725cc549413f8ed228e4302413b946e0772093ca99031211a423940e19186084a03dc07b03f9036e4fa8586815313e44d740a78106296204ec6351c7d01de359840080df2a6428184e480d729b42f7890a80d332b45488c990bde2992023c8ff120e2a9a01fc8331119005629d855b00ee1da45498015001e005c04e82dd00d5005603b8a930ed21de43bd803f15221ba444d85590a76151c2ad85bd161e2a0418c8069016604940378001089e091404d8015095e187c023874905021f944fa845c802b156c2a3853b00ee1da401f8a910dd22a4c03480b300de2c3c2ac812515020c64122809b0092006c50f801506f200f454a80a7099216c409f834a814f024c4ad833f01521094189406b8b061ffa034c55b00ee1da42ac8a9315020c6450f803f15221ba429d8547161e01a426e84c900d613742ad80770ab22a4c54087790bce0004018821280d701bc035855b0a8e14ec01f8a910dd201dc3b48a9300de226c2ac85bd053220fc09381e905c20c5c04d406b802a00c454a8213048a026c0248379007a16c409f834a80d3156c03b87690ab22a4c54083190f62349c67e803f152201a42f78c99055232b465a8a6d1332288c6e482a519ea206438688dd1baa1f0c0058675064619f434484a719ce1de450f85bd1c8a01ac349868f0bce3064614812900020a8c3e082131c2228340278e290d3e029c03b87790ef6287c44d80e1152a0052053cdb50bc2005432a8a951c0a38fc47e832f1d9222743c68e9d0b32122475986ad04b501ae2ad80770ed215645498a8106321de43bd803f15221ba429d85470b7a2c3c03781cb152601ac14c82e1062d01ae58785590ab601dc3b48a93150204ec50f8015152a0c6401f8a910dd214ec2a381e1041601ac06d801b06f2029c0498425067d0786693807719fa1da401f8a9100d217bc64c82a9195a32d45368a931332288c6e482a519ea206438688dd1baa1f0c50f80151c0a27c40058675064619f43448db51b7a0bf47078e290d3e2a542de8e4518520a6c2d484a9024229d43298e3f11fa22743c685990912386c2ef864f0cae3a7475986ad1d92096a0e5c09b05a2126c09d413f8152109409f41b185aa24cc27840e183f623b4070413b8632181c06089df09a600c410940db9526026c00f80608183181c1b985b080ef00fc54886e90ab214ec2a3855b161e06c410382310d220cf40f0809d063201dc01f8a910dd216f408b801b0362081c118855b0a8e14ec348833d02c2058c27081e1013a0c645498813098217cc297889b0b6616e419d803d01b6049409d8049022e2a4c04380c105e6024412081090272092414c842d0a8504ee10f88770492093c211841f03962a5429580a9052616c206dc0db0276019203bc09b004609b4109804f00ee137401840778c0e09c4011829900ee03bc0494271867600c426985b084db277c15d8a9508662a5a0d8c03f15221ba42de889b0ab214ec2a3855b161e08ac34981b10be6130454981e1150202741098319048a026c023826d057a09ca136ca9508662a5a023c0490f96218c14c8a951246021402383d50152073a122c2b913bd081e54b83f9002a10cc54a41e18042007c00c8a930ffe018413682d681fb0bec32b82af01ab177c703409b9526133410b84b5013608fa05fc779075d029e01e811701a901b60f08a2280d300fc5488069017e2a52034c01500d21a4c34886b480d300fc54885590a76108c042806d00d20274211804d007e2a442ac853b014e08c410982bd017e0f52053c0150d6a01a42118015143e00fc548853b0ab61bbc0d887e3050220942e6803d05f2085a036c0bf07b101a6040803f152202fc2ac853b0a8e156c11d806d00d220e2044c281010a086a00ac89b002a284450d8849152d00ce1618352802b00542ad853b1136022425a8033049a2a4a044c76910f500ce549809d010a108c29d889b0ab2156c2d985b90b7a2c3c0fe808907aa0af4019824b043a28e43b48a2e811302141848423146e234c51784b5014e1dec3bc824b049e022407e87790612108c26e84c90062084c15e8001056e113c2f387ca81fb256c049844b086e10b40fd82450a56208c3bf82168127256c1b48049009e085c16c8212806707f41ec83d5042603ec10b803311b500562a3855b05ce0bfc17280150ab2151c2ad8a931502024c17f8271002a0c92049c0930426013c10382f1053203f407881ce85e3024c092803f15220cf42ad855915262a0401f8a910a76151c374832b013a0bc41098299040d024e2a3855b013a0254049823e865709f41408836864b02cc04285590a76108c1ea80fb074a225416e42ff810a09c42ac853b04750be602980fd01e20c2423242f1874a027410b8213008a043c54942e78136028411f42e5802a00fc54886e9087e0a04042816905b90b862de889b01e90b5e00c806909ad09c600a82d705c205743bc877b0a8e156c16e8207106209c2103c0af010a108c0b480370062225410384d3022a08fc04d828485c3) (ReplayFast.packedGroup 6 0x1b1443c8c1918520bcc6da87b103ae0e4c4cc85e11c8a048451187c114ea14445068e110d12389c711809d0d3e227418082010d5203f20bbc115013503f60008c9915222a4c2538cfd19ce12fc70d85ef1d920cf4656817701fa38ec3c68e9b0819038e4238a9112be2a5400680e3106a217c4ea83830e7620340be83a882671a3c09941a18dd21bdc3b08a90826706c454c81b9042229540d086910d26226c1fc8271042a113c0678991026509c6423888d124206620dfc6cd093d068654c84f904e22a4437486930d220fe444d81b91532114400a8a55055e0594423888d053e0294490891b037e0684472844505aa1cec33882eb058e1da43ed8a15059a13c40d781a708e90b1e4c28132855f0854366849e84e31a4c348889b1532114400a81b114aa13ec17082710e3612ca138c3f9000209c410a42118d260c8418c833313f1081e0f98524837306e4103884710f1081e34886931136113c4c7813283731a44349889b05962a640d880b309f20c242d8837906e606e421b856b131e04ca0dcc1b905962a6418484f908a20054239889b036202cc2128917069200dc10882cb0eae2a4427c83491156081c4c982c684230abc22588470bce08d42b041b985962a6418484f90b620dcc1bc8451002a226c3498691016615a40fa8769089e2a4c0dc857f099a02d4292893508360844256820f082e050c2a7889509c515ae0fa8769089e2a4c000857f099a02d4292841b095a050c40b810e8ad3263c09945618426018c07042c79316151a103ca950afa0a043f98085040e0b1c1ea802d0ac2237a003c805000d0e0e4438227078e0e0c0c888e88a930904109446d810a16040fb8850836315a454a86930362221c0f1833683631a3c2b48a5504621a4c490891b152a221c1fc846d146e0cdc0dc8549036224220dfc3210bce06fc248842e8ad301ec54944eb856a09e40a28217074a13aa2b3c1dd1521159632988fc84e305943bc8271145d011610b83a5008a043a2b1c0150651156e0068a948a932a5451b883503350cce0b2844d0665027e54882c30a02027a2a3c043008218221bdce070ca60dea29ec0850dd514ee4528a9a89eb1e646e48648848b0214412420f882e088a106c4f51529082654a84230489080e54a84f514c1001e107820d0412080c39c82ef000d04fe52a813e887710ec307439987320e8445e8a948a6f1acc42f8833042900d651b80348a4709e429145338bda1d8228fc0850a3d14be03d851287bb2a440ae815713ea187c1ee431f8716295418f452d84a22a4a288cdc90a2107967648a9915363bd43b9845103c914ae6e485e10d01144646e85108a431f0470745119baa1f0a0efc20103bd142617d851289ef051420d44f588460902277c1170092044a1bfc37f059d13ae01d80dc81d3045407444e78e36139a270ccad0bde132a26ec8190e190cb6441889f152a1604185c569161e0c2a12aca99065a2c3c12a44d780320084487406980d2179215cc2b904d9011e0238e2e89ab19f46e48dd489a7014c28c836489a31b142d444cb996a29b2187c30f0c4d1326042821f029e1e8a0cec95f03390c5618a84ea8983021c3db43af8e7e2a420f5c0b304f207ac1d744a3952a220c25144b1908220bc31f44a99a12347a1b6c05506d9129649f893908bd12862118a95084a223c498432d865a2a6224ec54d13b20f52196c51906120cb20a0c0f302822d544cd449789be14041698a6b042d0aee15d89de85c7145c1714409842a12bc20442e38b360b8a1a7c373069d090654a80850b020902249ca9b0ef20672247c92f169e24b2023c0471c61121e1b98379121d08164d385d304090fae54a858507d60f4a1c7c88711160e3a241c8a3153111de407845f0e6111d62be82c913ae1202170c49105c111ce184861a88cb330465f8d111a2609bc3ea850888af140418489c288871af41ee443d833a2a5a0efceb10d52077a1a7c2c3069d10ee598860c8873061418a87ae885f2a6427c8520884f2a6c4af88c687bf055c25783de883f18ac39d83a885af21fc3a582d6883707cc25a44118bea000c1364181952206041b144098aaa00fa201c3f90339100623483c887ff140402085da858f0b1c0b983d287eb1e341bdc37b1c750fc62de831b03ad0f8e042821b0cde16042ff43df8dde1c3a1eeca910e2218221ebc38b08822a4a1daca99065a003454841d7872e075a1d7c2810fc90eae1468053038d0e9e21e8a9a872b09e43d240698d8a01a2041c58d01050e4e3f785a315210e3e53f8a9a8717298c54b4383952a059c0b683c7110e18ba1c0c4a715250df610a862d0e9d0d5e18489bc84e3056c13842db85b632fc15282a9193632645728cc0852f0a5c54a41e583ca2a6a067c15b019d0c0e183830280db2074036433f88ae2a6a19ec47515310cce0b18536807f258401f40898fe60222197c3df153101461848050865b16bc54c4283884e0a0a195c9fd08350c964e98a94863f2a6c243856285ff28b454d407b873a01ea05fc6f3017d01ce056807284ab095454c42fd89aa2a5217dc1f115010be618f891884db09b471742f38b86242a178c8cd15350b9e00e801903510b96011801f03510b8654c849915c213b216ec3351c7238ec2ef8e070c9d0b663d483a885af27ec31e424184822a52168c95f119907260e482268573))) (q (ReplayFast.packedGroup 6 0x178450240df8046008406f42038032006c06f413f9536257c09f41f7952a07dc1a08202856b250c15a43b595320c241da457d927a128a2bcc6fb0d1515b650c818a8ad713d4707451b996a146a12ec07b04b914de3b48a9a837b33f40de8a92860f0c1c1bc8536876b0ed454c452f809a14ba143c769050d138e3e984e28a67381c210452994d21272023c0470be912c608f82ae888b36f422241bd94ae06f224fca5714310fa61f481a8808f1d4c023444d99de12c21dac51907691116222849e8853178421443d594923b242cf436b952a0b242be83d480af08cc1148108805700ac02b810e866b2a4c67e84a704bd0b862bf80b4855f17842104271894e19320efc5ef14ae349c5498cfd037b34140c5c4a7100106166738532819b03343c6403f8a522a4a014c6f7005200fc11582e1152d00fe54b86f7030a062c54d8029087e2a44549822b089e349c3b48cad193230a422485ef0552138452b8ce70a66129c67e8a4f13661f041c988190e1a36fc2228335093a09c422d836b007e29d47088e290d3e259c4538ef3097e0abc0de8ec91d4e0acc1688a551c0e02942b581de855f2a6c115844f114e1bdc0148185152219e4157884705a229545188a35130e2634478860b02fe1134113456b930a3a52226c0eb033100fe4538861007e2a5a19acdc91ba1041e54889f511e21ea4083822683bf194c0668e3f066a0c040ef4029830a2a440148025045615ac54d844f098a2a543bc8967146e113454b456b830a2a4401480251536131454a888f0dc62a5a21ec5c508790b8617086910fc5106620f837086171a3c20c4183810a1dba009ca990026003c0c1830a856f01dc15b4045815e01122b4c021003e006414087f300c115962038e4487fb0c8421b83fd125510ee6de843a870f01541c345298f6230646148d27152217bc64c852919f90dee6df85aa819b15941bd40cb819a032c1a941cb952627340e5436b86d611ca2b0c33d09c2326a29bc4170a6d157e2f78449149d154612588b6814f093405344ad995a12b224fc49f06d737246e8436786d62bf41b3431788620c5a25ec68f11c105de1b98176869b1f3c1a6425984b212f43d0454f901e1ba40cf433d867a29b44f5894909a1152e03b88428a7f16542cd87ce8a6f00f4385453394322004201852d894e1352226c44d05e1146e53687bd053514464a684db927624da1c3c0530e510bb647b84db05d905f654889f502f90b3e167838709990b3e16785f889e30e4c40c44e78632154410944e384ce2414480822689bb1344527417d8c3e05f226bc52d0c2d135667d8a4e83472a6428081a289633414263429b853629b44f58949089112b60dc8cb513d6138464d844887972a4464c85ef079512861a48a570bde326a12dc67304b509c61c183930cea206413841878372061a24fcded13e112766f68a0c88e737b4344445b91ba1352222c8dd1bad110e40d84d48877206c6eb440d9a3a1742201cd1d14450b6e16d8cf287bf0b6c67a400b85b6002a152c2a519e50e4e1528cf487070a94005437d872617521a4c39319e10cf636285c686671b14335429b8536171a196c4b10429027604e8a98861714cc54c42f3865a2a6a175c5370d150b862018a9a82cb1a1c1be40cf82ca033a107c307041d0b461688a9a85ab007c26b419d833a2a6a09dc13b15350b3651b849c858f105c25042b594861fd20adc15b07bd0abe0ae833285431ff454d41e386162a6a099c88503c5048643988710c1101ae362866b054a349c099806b0242095454d413399320bcc099406b8d8a19ac1528cad196a01ac6938132853f155407a421190c2226401f413382660a7a0beca910fe6110a09accb502fa29b2090c2110dd21b1433582a51a4e306428d8121026a01ac14f421184221b14485421199360aa41528d2702660a84386821084b719d412d429f8542084438642718e1a0a8212dc4dd0541084667a8818840b2a4c67e84a70ced06e614d866a8363349c22d8135054a1b1433541ad952633f425384a882fb09bc1738639040905de16285b0826b33f4549800b094e19da099c00b19ea19d2090cc290f62061a07ec2fb042503761d280dc81c710ec54840c1801a096a05fc6f30b91027628084e680ef2a6418481331d2a2a6400a80c108662a5434781d71c8a381c03b85e11b9236d41438ce70d8a19ac1528cf3185230643d8818700d620640ac8c990726296c2e8881b1baa37ac4f886730cea19ec340848b1c36389c34f88551522048425f81b1037e17bc2f38001067a32b40d68a171c1e388c04e889d04021aa469380fc80ef01dc0f98a9280ef226c07180c108662a5409a854d050e02fc44d80e3018201da05fca91056a03cc05f4121818210cc54a813513b21534143889b153206c42af846908ce152c28982c106322a44090807701c504860598031006e1dfc21184cf14d603640bb40e38bce211c17a40c182662a640d88a55016607d43b487db0fba1f7c50a812108d214fc2a58513063208ac227884710f20be401880e3099e1364042842301821dfc0bb889482431de454c8015036204842f3800104ba0c2429341218ef2179c54c830914aa2a6400a81330fb61f743ef8a151526038c4238769094e33f46738c9905520a946798d091a3e19cc33b8d270e1a0c8c29584bf1d2a37240d88e1b0d1e) (q (ReplayFast.packedGroup 6 0x1fcc0728a9b00f60c2421180d5161e119c2348513024a00dc01884cf08c60d2a06acd270a5e2a446568c99055217bc26583df10321c346da80810dd20c2c614860908762a5c3f980e5153601ac221803f06f6127427a81350b7a391425f8a750a5a161444e85991d4e1a9c2cf822f087a17e453c863501a904d60408a910fe62a5c0728a9b0b022792072c7690a960c9a040c0811531027e2108a2b08e6161426a4081952a0c2409a8a9107ca0af402081fb08462a5c1438a9b05060b4c03d82f90e361b440f180e50b720fbc13b809f01022452072c2bd15362a4417c86d103c601ec289871b06ee0dd414180410612039446285170d060f0c1e685c0826b2a542118309152e0a1c54d87f30aa616e42d98b0f10ca01ec09a80410a020f9417c81fb057a0ddc368871b03c60fbc3dd828904ee189404684e906ba1dda09aca9508462a5c1438a9b026a02141b541359b6a01ac693852f195a1fcc2a988651852146c0dc81350e1a110c54a8a97050e2a6c2de8e070c451896280828504a60e32311ce951a4e32b43f988651852146c0dc81350e1a36d43048445193211242568e450bc2386c0de88550c1e12e4753460f9456372406b4553952a108c1848a97050e2a6c307846908ce01ec0928513006e00c4267834b08c70ddc54d842308c602f4042859b0b2a14fc3dd85528c1f2a5c54a8287153616044f245c1844209dc04f44b99d2a161444e8483897226fc75c85cf0b81106652281e78bc228aa033c1e700cd0d66374880f0831078e0f18a9a8257120c54c4105820a2a9206cc0810cb60364140812a84c32a444f7873d0c1d095e28b850d04c2095a187c4f906120afc18783590b610c3e03182bf061d157e5488c990abd186644186468c1333f45498609031509be08b803d06f2297a12bc257134e09bc4ab80588bf717e42fd84bf1d521e4a23cc47905ad184e2248402875b0eb4548461187d2281444e852d137e388c2fc80d50c21119661484ad195a074423287b50c2918463c985a91d7a0f54117460d8c5a0ea21d6c621075913be11984ee8c1312b46568a91193217bc22486148c0b177c52943279536223c193448388a2120a004ca51001117fe2fc83888b57388c2d5889d0bfd17f62db85fc8bff1664425848914f217022ddc9bf0bf1135642a889d09a9002e1ef800a8a37146c1ef44d5937e08042dd4403893e062c26a840287d31df42c285df0bfd0b7625085851c460b72195c94f065507260cc81c8838326e40e08226837b122c05d84451c5e38c408683e9037913d62ef84f48b23164458d82b0897326fc355859f045e10f42fc8ebb097117062fc857d0b8116ee2fc857d0b75180e1e3874705d917fe7038a2a8b5b3af42d644739c3611ca206c49f081917f62fc843c85bf339c16f451b895a06e428d45fb9d861a522d6cec30b5915f6760857c8bf33b0434a45f19d3a3ab22cfcec90b3d169676485a48b533b243314415882a16a2239c4730b51122e24585a88bdb105434b45cb882a1a6a27ac4730d350d261a489c8893b13d424e452d89ea3842250ca691c21104614087e2830f061c20842df830e172a0e1c1c305bd06160c3818480b3070c02c437d86fa2a6a1ebca5507ad05f62968a9a826b04d4549415d82ba05f20c3c187094117a65188a4b145d179654d8a31149617fa2ebc4d10669175654d88a112ce0bfa0c3c1870ac1174e4028aa6839b386c0ca4185830a07341a8456d953615b43004573953629544af8a37110e0bfa2b6cb550bf911961a48d0481ab212c06a83f4882315b42f78465193610420f1c5730b2a078a1fac65307e9161631a85aa832b16140ca45d1801a326a1bec5bd08a227921a8cce719320df44008380838b06ec47241c389f20c24162837306a107060e281c1152e21140e188c88a5b28cc4e544dd995a1372206c4c70a5a103226eca91193217bc26e4083849a020a2dbce9d0b6d036e71783b3152217d415c80db11e1172e54985cb0ada1ed41be45cf84021aac25f8ea88b97062c54941a78f52069a2b0c3330ac10fbe02083ee8b8f0f7c40c44f186f226da254cc290f620df2208c37d100106960d28794826b33f4278813509510f9e208877c87c30f841f38aa487d72a54164842307d516162c2864e8b8b193c198431781620c5a2e1c3970fed170621e822e8b7710f40ba418785361ef40c345af9d3616ba198ce390661122624486a88b6f1224759420184021aa22d7c2011d6516ae7148e3e8b53389c34e45a78ce619da1c1c3830ce9002e00586748b4b3bcc35745a39de619922cfcef50d5d15f677a8668887b3bd433242ed91e60bb21bfc57d15290bce228843c8307060c54a417d82ae05f2167c37f059d058644d82f2819f058406742838b660a0a1bec34906f9056e349815a86930cf41a4458f84f2052403f81f30afe28821a2c3450f91061e0c38a6c89b7252c26d458989161a6a023c5f50ea2011a019c37300650fae19d87cf01020faa297ca990a5e2a5a2a4c9f709d114be1438a9b04aa152454886e9050e2a6c28c8a91001a2a54549852f061213a44fb807b009a1af43f9860b08c21c7439f81e90756179c0af87808a930134548800d152a0a1c54d8189152601ec54a84230682152218ac2c90629161e281899a840b002c102428389fe0a0a12fccfb04bd094e129833a8b0b) (ReplayFast.packedGroup 6 0x22747228565082e0e841cf83c908720d2c1af809c826f004c0238a99061203945498a9507360972095c3bd07c9027e0098a991526011c04f85b30b722c3c2ab80db152a177c6da806b1a4e14bc6568c29095a171c38684431c0a386c05d8b051c8a17846e483890ab21ec467e8c1908ca062c0368ea681b70be4280804106120e74211839b07ca0d040fd871b07760ecc1ba8377044204dc142409f9532011c17c8013061203941a08a950bbe36d40358d270a5e32b461484ad0b8e1c342218e051c3602ec1818e451d4e2a5c3d88cfd1526178425f8287013e3a5421782571b9201b44008c1908c9027e2978a99008e0be4009830901ca0d0454a8a971a4e32b461484ad0b8e1c346da85e11c0a386c2ef83031c8a3a9c25f828700d6110c05d88550d4e167c117843d0bf226fc44e877d084237244b7406d888a01b2023c04715221fcc43240479532027c1c481fd1c3636d40358d270a5e32b464c82a9152217bc26585c70e1a110c2f080131852182421d8047160a16cc2dc85570a8a391406d85df035217b4294877d113a16640958e05145600fc711884b14ea055206dc013008e2c147228a990a5e32b464c8c290892349c304809f09f20e240fe8e1b1b6a01ac1548a910bde132c2e3870d08861fcc37483090bc22a547038423059211140de8357101a1cec30780db0b563a9a0aac4890c9e167c32b85fd045d04ae27c8a9306120ee41de83c1076e0c54054805106820dd4110805902aa0964129823e808f349c2978cad19320aa454885ef0996171c3868db51852182421d8a99013e0e2454981fd1c3601ac22183090bc204ac2178a971d4e124419580470bbe17b413b8a47152e0cac009889f08a213e454886bd0fe61ba418483b9077a0efc1cd8315141606bc1ab86d1012e151c35b880d04c20c7c2408475131625dc39d873903820c3427183da84ef3814222803f0efa0dec2b58e2302ea1664353859f045e10f42fc8a79066229d432740478a5e32b464c84491a4e182454c809f09f20e240fe8a910d7a386c6da806b055217bc26585c70e1a110c3f986e9061217840098a951c0e0e5c21182c9035e11140de8e4506ae151c4068dc913e61cec023806d81ae1df4515889d1c4601b204fc09f15221fcc432409f9d2a07f46da852f0026027c5828e4504ee06a470d85df1a4e14bc6568c9905522a442f784cb0b8e1c346da8c290c1210ec2f085290efa227403584430bda215454b84bf0402167c117843d0bf216bc4258e23094200fc53a42778026027c5828e450a5e32b464c8c290892349c3048e9503fa386c6da806b05522a442f784cb0b8e1c3422185e1152a381c0de844510aa183c25c8ea6813f349c2978cad19320aa454885ef0996171c3868db51852182421d8e9503fa386c03584430bc2027c2ef85ed04ee36d40358d270a5e32b464c82a9152217bc26585c70e1a110c70d85e11852182421d8e95013e177c2f6801303fa0e5c7228855152e12fc75386a70b3e08bc21e85f9137e22743be81a90a5109de70284450efa0c0454b84bf1d4e1a9c2cf822f087a17e44df81751456372406b409f9a4e14bc6568c9905522a442f784cb0b8e1c346da8c290c1210ec0fe806b088617840098a951c0e0e5c7228a97097e3a9c04f8dc901ad07f61438a9682eb00e470d8e2280db212c03640c98d4e00e4064401380262a4a072ca9908d2149a06ac3890b5501b62cc8a79091201b2064c9bf00db167c036408194f217e43c985a91d7a0f54117401380262a62036c5f9005f10f4117401382ea13e4141804104ee004c18586f70319004e60c80d51c0a36d40358d270f6209dc64d8c290a5e32b428d83490e1a110c04085df02ea0a0c54b888300260ca427c830902ee01b42228589041e39142b185e1097e372406b8a2b1d4e386c2d5401384ee05d40408883061200bc0ba828300260be4040888306122a5c3b48a3d01ca0adc19382f3050210bc095850d0a2e0c3c38d8735024a1b4404781fd102601943c7811b023203243dd8577112d00be54d8451085e279423e802e84ef1ba43f98277101e1a3c3f2427781aa38146da806b1a4e14bc6568c290a3612b440c870d088602042ef8a970fe6039454d820f0bc209dc2c48e45097e37247538c1903a2077c06b8a2b1c3616aa141ca910dd20c2c2978081152e2a443f980e51536083c7228db500d6349c6568c99055217bc26583df10321c3422185df0bc203547028c290c1211142c481a91456177c54887f301ca12fc70d85ab1d4d05d654b80810ae605d42de8e45050e3a542f080d51c0a01ac6da852f1a4e372434085611d4e08f62ef8e1b01760d7442a870d12de10840f14175952e02042b9820f1c8a3a542f080d51c0a01ac6da852f1a4e32b42b0823d1d4e0a1c25f85df1c3602ec42a86a70b3e05d421e85f9137e22743be842105050d7665685c68507171c3868dc912dd08f66e48680835330a46938609047901b62978cad0f6230a4693806d05ce163c0d442779a4e146c40c870d084237244b7423d9b92035a107c5bd041d078e3be889d090504d601c89bf0bf216a411783d51d7a1e4c1988e1b0c9d035654c830901aa01040fd837706ea02041f283d1078a0f3c15e8a9708460be411e80e5153601ec14186d1118a078c2dc83ef0f76088414482770c4903560408a971522)))) (q (q (ReplayFast.packedGroup 6 0x1c342538cfd0b4e0c8c0c18e9503e6391425f8ea700c60d041608a91193211ac3b5880108b6372408f820101ae14a423988550d4e18444d9806b0a32049a120c56f00ae296464c82011832116422182df03fa0cd41208dc9148a039450286a708e6091a120c20305ce349c04e8a9700ee339c61481b9054a06b43868cfd094e391425f8ea715223264100846b0ed6200421d8dc901ae14a41208610848f0b740d9424188b20cd2100ca91010a36d410889f5084600f40e985cc80d3349c04e8a9700ee339c61481b9054a06b438684a719fa169c19181831d2a391425f8ea7002a2a5470285df08663724295877b0ef2126c6da85e112de10842e588550d4e37243d88c2919ce391470d83b518321df465681d100d20b7c44e89b3010229d420c89e080c307cc030809b04022a4211bc1f306f20dcc030421b901e003438286ff0e0618343364183813a15fc103801508a206840f98a9700ee226c19582370056130410885bf0532017c4a5813f152206fc4fa81d30436178c079814308fe092405c877b107e113c24d822b152a0d0442c40b99522257c21985e90fc62a54177824704c2060c05c41d395220a0420887e5089e056c30f845c805702742bf820703e62a5c03b84f9061202f40bb802b00321ffc0e980b50b062a4413a847f040214fc2d8402b861213e40bb80590676085c2128423058e16c41378a95086e0b2c23f802b146e1f34062821a846f0fb44a8820b058e167402c421d87420bea10ac46b195a349c2688402821732646568c190215072654b82ab01490456092809309ce0d6c0e440d98ffe045412683b1052a0362100c56904f90726100810e836b23d447b8258834f105c02c4139827228220c7c6b30c1505ce0318240820307cc0fa819d152d033e486896a805f2a4c347817307e22a542ef809d019e386c69381a319320aa4614829b07261ec460c83490e1a0d447028dc902561df4548800d195a00fc20c8e23007217bc1c1832308b602ec74a8301094e339c67e82a304ee16bc2e7802e81df2a5447a8592819f0c5c18d80b3019e02740b981010b7a1a4c0c7841709f203bc1628a9706e60d4c01b8303046a1022077c4170afe081c26683a500ea03bc3e441018afe081c2de8417025e038426683a500ea1f24077c0370605038627c8417062215fc22882c50bb616c401b80ef020212040a183c905f603820bfca9b07f20bc20b9c0cf0d262a6c227817f02e61754468417f8ae62a5a0b9c0cf0d26113c54a8317010a1de40b9854d019e02740d18a91010a104c49487790d26063c35a832d0fbe1f6c0fa80b3099a087414a817f042e0e9411b81a70f9105fe0678a0f031e1a4c22787790fbe1f6c4938929124a068c11c8215036a261c0bf81c8842b1ad431f888082e7033c507854d152a104c0c786b5124e24a4492821502e623bc440421587a60b2c31f88808267113c54d40cf8266033c54d8a55152d01d60f78074819f1a4c34880cf0dce2a5a067ca9703462a4449486910d26033c1f88a94826704cc54a83f1124e15b2097c117025d04ce49481a315221a4434981330d221a4c3738a9682672a5c067c133042a1acc0674277952a38142ef85c483c309e40a281e10db6251205fc779017d0186266827909ee0182053c0a7092d068e05884c303462a542b98a96834716f418d80b1082e10c420582f9073e0e8420081a284b311bc2a7425789fe09ea10fc21f1535007e00c801f0042018211ec3090625083654a83410419060e28f841c801327f400440fb81f6060a112ca311535088644d8a9a843f226c1684199846e08940cc4201828e0e920fecdc9023d059630e8164805f2a5c75384bf00ee00ba0fdc6dd0f52089c36384d6831b127c0c641e9953622a43bd860083532a4c2538cfd19ce06e415281ad0351070616e861110aa08020decdb50bc206c434041ab853632b42f7861283530a6c226418d898e0e020c5cce703720a942568819195a2a4464c85ef089210320a8c33d0ed61854673815109a105760068cac82ab1ba437b836282a314bc6564131810a09fc2c5821e820b04c40a88104829715fc1be402f937e00ba09bca9104f20104395409d826e004c0d5809d0dea1bcc2048a96813b04dc009809d152a220c49e875d0f0e1e5c3f4413782b204da09fc29105c504de0098a9715221ba404e87f30fd21d9c3b281e90d261022072ca4501c904ae6e484b081930c04064409d813a2a544418013127a2a5c40888051666118410882b505fa06ac41e8a470eba179c20484af09460a5c0a582ed078e273c36386bb0c2e1e243c185f281cb178429440db8efa22744df85f9087a08bc2be86a710aa178420a409d96662a5c009821108c2179c0ac809c813f16e428b8484813b2a440ae86a480d732b42af402f8afa1e4c01740478afa00be2d6802e8027004c0238a9b114a04fc54b4047813e011c54c8501008201ac04e830b0dee063204ec6e90616027a035ca99008e0c242f0801300d636d42978d271d2a027458285591c8a3a9c6e4868101b604ac70285610479036e54c809d161e011c00985570b7216cc54980db1529027674a8e1b1532011c280804106121784009806b1b6a14bc6568d2701ca2a5c75384bf050e04dc2ef812b1b92381434080bb0ac2171c386896f08421df418086a70b3e08bc21e85f9137e) (q (ReplayFast.packedGroup 6 0x7cc17041cf85de09a42e987e4827b0a04139407d952209e409e824280e707e403980ad00fa160400a84ea808f17c4023838883931a9c2dd8172830712242fc8172802f02140f08a9a8023004400b820c82e7060c0b985a4830f0a841f18a9a830b061c0c281be838b16cc12b409f8522027a03bc0770925001e0f9800712190636673818c8383096c29541bf995a208416f4183830608ba0d3ce950191060e2d180070879033e00380ce8297001c0a540d5800e03520bdc00703c5011e00380468193001c06440db800e036a036c00700d900260048a9a82eb001c2d54173800e167a0b7c1bf153500d601a8a9a82d3001c0f2416389822a6a0a0c1411535055e1668a9a82a3001c19f414f800e15c209fc9d9153504de3378a9a826b001c4f2413186c22a6a093c007088104763f58a9a8237001c462410385322a6a07dc7fb153503b643c8a9a81bb141c54d40c58e922a6a05fc007091902e64538a9a816b259c54d40af941e2a6a053c77b153502464478a9a8103257c54d4079946a2a6a03bc96d153500be3bc8a9a8027004c54c8077057e1bdc0178a9903e600a429c402f8a4a00ba03bc307062213e40bb841700262a4413c8757026e01e40f889c4805f13e401780b1062205dc18381a7074a02d42b4808d04160a2c3f2406b9456372406b4007800e2a62034ce1b0bbe2892031c12501b9015e0b48103042500ae21b84311261005607d83d8800f2a4c0038417000e0c6c00a802b0a82088a015ca9712be29540318a370866001c0d18a91001a05bc374877900ae226c0f9807700d20204015895110ca203c3238569083e153c3d48227039212441d482390896015419d836680572a5c25f8ea700c6177c693809d19ce001c0d18c9905520a940d6870d07060c8c29580691c0a37242538a91001a138467e876b1002047c15785891c361df4614806b136610640ba85990d4e388c374889b005629d474a813481032a4420483250cce27d430f8a07078d01a61f8800680c7001c1f88a9480af001c54b815702c60cdc1f88a94808b014c048808d06761a140e24007802a001c3748a9105f20c2430d855d0a11006e2118056800f060c74a809d094e339c7228a9712be12fc03b8d271d4e005467e8a55000e0fb425e8951017e172421f8db506421dec0b785e1058e06c46e483330d020a940d6870d12de011400383ed1b6a2a5c03b889b1b92349c04e8ce712a224c419982a5035a1c344b785e103621a0416380bd12be295425e832104160cac67e81831d2a129c0f98e45097e3a9c00a8581010a0b541f1882500ae03cc19d8a91193217bc36a81511002035c294847310aa1a9c00d8e071456161444e808107ea29d44d984dd05d210d42168062808b2a5470285df076a108465685610b961dac42a88010d4e035c5158605113a0204425865314ea26cc26e821b07fe326c51385d6803722fc49c8262800f226c54b809d19ce129c03b8cfd0b4e060c74a81f31c8a12fc6938ea7002a30a40dc82a5035a1c3419180690b0201ec70d8007086e0a641fe89311b6a10942f0844300ae2a4464c846b0ed6200421d8dc901ae14a423988550d4e01144d9806b001a013419780a6800f01a403d809d0b0207cc00d800708da09e41608a7b05f20c641a084670575001e00a813f013a01a40428a970656226c52a81f312be01dc548800700aa02bc10885bf13ea056c0bd894b03a6113c33784c901e6092405c40af813a349c54884a719ce2a5c67e8c9908d61dac4008c2903720a940d6870d000e014c0fe806b1366169c191845b1c36060c74a8e45097e3a9c6da85e106f614a423988550d4e0112053c1730425018e264851f0492150c465803d0586133202bc279014d011672284bf1b921842003cd27013a2a5c03b8ce7185206e415281ad0e1a129c67e85a706462a442f78c9908d61dac400845b00d2386c2c0832b1136060c74a81f31c8a12fc7538057008a047408d8119152e2a4400d8015027e01dc195889b14aa257c12884cd000e02f41278a97059e2a940e7850d089603b41b480a500a21bec2ec4057829e0a5414084110fca116440281fd066a015c6e48a4501ca36d453a84730bc2070202bc95f00ee28542bc883e808b2a5c00d8015027e01dc04e80691c3601ec2c0832b113629540c18e9503e6257c08780af0a260114693809d152e01dc6738c2903720a940d6870d094e33f42d38323152217bc64c846b0ed6200422d81f31c8a12fc753859500ae053c0988275070a11640fe83351b922914072847310aa1a9c3088db5042227d40e940458ade01841a0802304da018c02283e304fe10440f580c501860b3c40281cf089603b405283470df620fa031c23f012a12d2022c09d049e092406f8d27152e339c61481b9054a06b438684a719fa169c1918a910bde3264235876b1002116c00a80691c36060c74a8e45097e3a9c04b8dc9023e17b442a86a71a4e30a40dc82a5035a1c3474a8e45096601141db865e808b381c258877d113a02044258e231a4e106422c83348037005454b8077013a01a470d807b010a16046938ce7185206e415281ad0e1a129c67e85a706461ec40c18e9503e6391425f8ea70032006c00e82e70406012408b80450a26090400c801d003601141018015152e01dc04e80691c3601ec2c08d2719ce30a40dc82a5035a) (ReplayFast.packedGroup 6 0x2746738c2903720a94693825b10321c342958e051d2a177c7228c190f62025c0c2806f043221540038e45001d027e04f8309013a250449e86b1038a0b4c1b98377046e03dc02082790aea04b410187cf00fe0a241c68216801f003c0bd40b78612140405b8279008202f404f808700fe1f3438082cb00a216c41a687bb0676094c1c840b7813a07cc2ba824f046e296404387cd0e02276a04cc09d08da097200ec5b701323aa400e4099897e060a04bc7b118520bdc0e8815d1935024e6938c9918520a6c54885ef013a339c22c8402811717841f4407594f21aac2ff817280e33724522406f9b9212c2027cdb50851011e04e8ce7195a0b6c69381c080770124137803b075d009e25685d1053500962d785cf0bf605ca00ac1c90962004e20c8174800f001c54c400f845e2272003ca9707e2004c2a68a93013a07cc003801501620874218804708622a4c04e821d152a009c30c81a31522001c06086f7101e107c009854d19320aa4270888303e6339c18d8d27001e07940378a95000e03040d18c99195a134454a85df1c0a386c693809d19ce068c64c82a9054a2a4400380c110321c3412d845b0176009474a80270dee203c20f8619092a3a9c095877d0192013c711406f88360934125806b06b216841c58071017e136404940478746011c05f80970836133411484ee80d705c435c81fa809f068c54885ef013a339c69383350a4100965498a950026153418d85bd08a2049c045847b004a13b2013c09d1526004c2a68ea71a4e339c0d18c9905520a945488007152a030440c870d04b6177c70281f31c36005461483170162087421881ab099a116c20d80bb012e011c01384bf021e013c0d18c991852349c548809d19ce06ac7028dc903921062027c12b074a388c3be8207034d011e2de83c90235004e0d18007152a03040238db50bc2004c74a8c9905522a44270809d19ce386c69381e51d4e12fc54a85df1c0a02746738c9905520a94693825b10321c3422180bb088a1df4064806b1c4500960038027016e2a4c2cd838b110603040f981a315221bdc2de84910a1a136409a83fb019e18642c883588027027405e8417152607cc18d8007002a16f4228857f024e052c0a781c3060e13e42cd807503a613b41e48275002600940914047952a20f404e8a93000e1bdc0d18a95008e052c1fb84070afe24f444181f3002a0dfc2ee819b11ea04f40834047952a24f41958883152220f44fa82fd064a03bc0cd894711e6041c35c87f90fe20bbc23c83c6800f2a5c0038a9300620e8a00ec6ab008d001e18d85bd09321464693801d185201bc00381a3013a2a4464c8ce70355001e003809d19cd001e18d85bd0932145c00e850d152602c425f80bd000e1eec2f0809d0a32386c1f88e05152a177c2728cad1852146c693825b10321c3422d80bb03fa10843be804f043636d2037c1f31525013e5498317002a13342de8007086202c418d84990a2e143475384e507e22a542ef8e051c3601bc549821d0b7a0d7c0278ddd1b92035c5158e2301923a542bf807502a101be08780cf074a0464096814d03da209420780c702a5007618d85bd093201bc27283f1003a02640d18a9081332a54248851901322a54374880f0562107c1e389510656220c30c819f0f2a20ec1c58a4d017e15342518339127e24e44da84768133203c2de81a109f60f5c1c78a91083e0ac43238370803b07cc549401583462a4400a800d152e2a4c10783fb073e0e840118021034602740f9833b06222a4437480df002a00142de836906de015407880e1022a027c2348007093213b432f8097013213cc13a824902320a2420d801d054e14d4596873f0f3a1cca070c6e9101e186416c40df8922143428b801d9a4e027467381a319320aa41528a91002a003427088190e1a096c2f78cad0636386c00e802304da037c2de8dc90a562a4c0f2811f02920384409880f1852090c05881d70892013c7028335096210643be8e23007216640b4817b0792022c2bf812700ea08cc09c40e181be027467381a319320aa41528d271522005400684e104b62064386852b1b920c6c54b81e5023e052437485ef195a386c00e802304da00142de82b1033e090c0eb80551c0a1cb4258877d070e2a5c04e801503462a4400686cd19ce349c64c82a909c2079454985ef195a0c6c70d8883003a008c13680050b7a1c5c3d4873b0c3230a40eb84491c0a0cd420c8e23007216640bd80e1127a08440ad883d0975090e04e8a9303e60c6c67381a3193216f46938c290162075c21884491c0a0cd425884190efa388c01c859902f6022c22880ce848313e40bb415582aa1ba445c423f8b02091211cc33b0d0908562f78214845f177c50e4219888a16220a4ce1b0401017e0a482790432017a0a8c3c902a106964e88a3f11ee29340d28266822f09e44c4898b0f9a0c72033c8fb0ffe0cea01dc03b022e019a111c5df0b11086e1a18344840710942e641c9995a00fa0d9ce95113a0c040bdcea7152e3a5425f81c881ab1df406a889d145606cc06f820302f6074c74a420d8a520fa2100c5ed082a177c29941f99c0e386c24541f1993213420f2ca9319fa09c20f1cce704d6133412f404b86f2012a039ca9508da0d040398212802b2a540428581072e104c00a41e19a4e20020cfc619033d01862c0806083a7))) (q (q (ReplayFast.packedGroup 6 0x35c2f08007013a39145488c990bde04a453a84a10b0a22742cc804f002a00146da8dc901ae178425080071c8a3a9c0348074809f00540028db51b92035c2f084a1000e391470380cd00ea3a9a023c4f503f100ce04e8a950022108c0394015813a339c00a8d2703c900ae04e8ce704aa32b416d8818803b028c240401b9b92013a00ac56104aa0f2a009ca99000a0c2404e85810035001600e8a951532160402f801300662a444fa86e9000a21cc50385f5152e3a9c703802b000e1a3c4a88015152e017c5488013000a250c00e8a950b0227d43748873004e0cac49d845f13a221bc5a38865053e170c37c89630412266a015c02b009a021a015c01d152a2a64549805f1522160400989f50dd2001443980270e7e00cc50385f500222a5c7538e0700f6084c04380ab02be14641d54015803a2a542c0805f002600cc54889f50dd200144398a070bea009c54b8ea71c0e1a340ad8721010d004e0f98a92800b007454a8007013a2a5c0028a931c36129c673805f19320aa415281ad19fa084436685e70b0200cc36385f51b920e0c54886e9097e3a9c703806f091e1c644318561053e1dac26383230a5602ec00a4005803a2a542c0805f00662a4c253800502da17d43d88071003a2a54003858100be00cc002816d0bea2a64009838b152e05845268a910dd208441958ea71c0e01bc07a85bf0e7a252c17787e50e3a021a002c02b0026007454a8007013a160402f803302e217d40028a990716386c54b8a93094e339c64c82a9054a06b40b083091b920e0c54886e9097e3a9c7038e451a4e1c34191852b008e001c07a404798521ec414d81e5023e12c406d8e9509f20b2403884f100c100ae00e8a95013a160402f803315220214374806b152d004e0338a970896017c54886e90422007454a806f0026017c5488a93003a2a54003809d0b0200cc37487370e461cfc2fa802b01ea227c211826f04160a4a015c09d19ce017c64c82a9054a206400e8a971c3637241c184bf1d4e381c614818b064614ac05d80148027001c04e8381003a2a542c0805f00662a4454b82110dd201bc39b85f515320c246e485ef193212fc7538e0719ce39143d88071091e218c70d8013152e017c5488007003a2a5404e858100660844374806f0e6e17d41c087b100e2123c549886d08461cfc4fa89630d6611c422389d105021fe407585bf113e09bc1494013853e1554614802b09a6349c65684490126062c0238335096202ec009406b844e041c0358264810f386c2f08dc9000e02746738c9905520a9454885ef097e39141e5881908b206340ef811f0962011c0e48149002501c600e809d002217846e48ce700be326415482a507062a5c10884bf1d4e381c54a8a990d1e179c60c8c2909522a4c11a807b03520d2410983231c36078402680150a56047c100406f952227d40038581004e21b424780b30bce010c262818e80cf007454a80070b02017c0198a91010a27d43748a970422143c033886d091e02cc347877f0bce108c02182b90d66034c305872300dd019e00e8a95000e2a5c02f8a910a1e019c2c08033010a27d43748a07004e17d4391806f01ea0a7c44f89630476029425586dd0cc2239a037c09d19ce017c64c82a9054a206400e8a971c3637241c184bf1d4e381c614818b064614ac05d8015800e0274614818b1c8a024c00a406780be2a444fa86e9003a2a542c0815b0c3e1c7c013405f803a056454a403382ce00ca013ca9101c6009c406403f83e62a4a019ca9113ea1ba40b583ad020e009e0798088803b001c54b84bf1d4e37242f0809d19ce00cc4a88c2903720a941c18a99004e206400e8a91001a062c1918681193232b422485ef0bbe391469381df023e2a4c67e833500e2039470d814902ea128454c809d094e0074548800d195a17bc64c803312a230a46e48ce70f623064151401d82b20072019c01d000e24f4441893510d600cc01f8567126100ce0198007127a007444189350b02021402f81dd1261017e436886b013a2a4407186e9152603cc156880c80672a5c02f8007110624f449a8869003a20f454c832b0c062a4c033809d03e6108c18488830a0209e40208033001e29ec32380030b41019e2028a910e7a1cec39c85a10322064c4678a3f096d017e0038883127a007439b8a9103ba24c200ec01d1526019c007403f8ff2044200ece050f62001c04e8ce719320aa41528a991522003465685ef0996349c0e088190e1a3064268840300de088c6e485df1c8a019c614803f00e2079c2c2889d0b322a4c67e84a70546017c00e86571c36193a033c007051d017e003809d19ce391440f807103ce0a8c298400f813a07cc00783951c0a386c0038a99013a339c61481b9054a2064693870d0f6209540f983951106027c2bf805f010e142c47a88f90e8a025c03788f3016e26444c28a3f02aa045c13c87c50bbe096c29580bb195a0c247228a971d4e0cac06a807100ce1ea40fd800303a6090416b86210c75019e693809d193604a2007ca99001e2a6402085010612019c7028423045a0262033ce9504aa001c04e8ce7185206e415288191a4e1c3412d852b0bbe1ec47228e1b017621540bd889d045e01bc60c81be801f027c441809d04f207cc1b98379046e29ec2a6800f016e0c942918066812f349c04e8c19037d003e6da80071532) (ReplayFast.packedGroup 6 0x20c3ba827f0416006413a8281153200ac00280b9015a1ba4409829103d61f940978693042e102428e83e08033032c032400f952a02142c684f1001e12d2005c089007e000c00880171522386c6568c99055217bc265800b07be06b4253809719ce33f43b584c7064614ac70385e11b92349c0f88215066a047c25884190292161471180210022005c54886e904160062010ce9506021ba40d9817b0032391401c880f083e0c1415c40199d2a0c040d9817b1c8a00e418b826c802f2a64184850100820d4c1b9833b074a01fc2fb401180062a640068cad0bc237240158011007e027404480a519ce2a54703854d040a0b6c16482bd035a349c38683230a56006417281ed002e084c5488c9903e21eac1cc8215066a391408f84b1083205242c281b280332a640448a95057a0b0c01f80a5010e00840158003153200340088089152a00fc052808705860af404e854d1c360e94656820519ce0b6c0d68d270e1a0c8c29582c91d2a33f470380a30bc2129c6e486e90ac2079408f84b10292008c40987d70fba203c00c84cd042e072c25a857b012a0492011c15909ba26cc20c85851c460c04011826f0dc221dc3f24023859209b401c817a80432a4403e804104f2018a00cca99061209bc01e805b00760c5c7228019085a10d403984570696140c27984fd02f2182a00cc26f00b601240028a99061221f40d986c707cd00460fa8539013e0af454a400d805200c2001c00d153202ac18485190c0e0134165803f011202940518a950a9a0af408080bf00060a3400c87ff03960ecc0af80fc8007004413f8101007e0294043854d01122a5403b80050056146418480530a5e0204264801f104a13340468239090e000c01e81990dba075428180a68023040401f80a50a9a022454a8077000a00ac28c830900a614bc10b833b011a08e4001826f007a012c0ec81990dba0754216843502f2161a006ca99017a00440068a950a320c24035828d00a614bc05080c104ea09fc01084f9035e16340548101032e030c2928023008a0faa010c0bd0022003454a830901420f9411e806b005614641468281004206240af81ef0dd20eac39f880d000a029403d80430a9a01b41a781ca804302f4008800d1b9202840de8e0700d614bc6738a9506120f9464c82a9054a06b4693870d003607e413f827500a208f4042804d051a014c1aa8e451c360294080854d07a60084266805d021a1df40d9405d80a60084026852f042e026c215810500ba20b44ba40c1817a0044050823d0056003454a808500d6014c2978005014a0404264854d099a00841e940bf851a092c215806d150502ae164855b0a09011621a81128047001402240218612008c01080f112e10286015800d152a1464184806b00a614bc050828104f200140528077042201ec080854d0bce017c03983dd028e012c4a940a180d60214026828d0a5e028411a815f03de14543d3808c814300ac28c830900d614bc1aa8005014a01dc1088101099202042f380a1049a08e42df408d8a320c24029833b05d206ec17a807280231464184828d00a62a440c0807d0a02010413c8757028a0d4c055837306760a741d28063011a03a403980e70022042205ec099016d011e2948046800b00141f94017800a005a05cc00503d102de002821e816b00140bf4009800a0022059c0050bc902be002817c8053001401440ad800a05ba01ac005006902ae0028162814f00140a040a5800a0b42051c0050339027e002813a80ef001403b4099800a055a04bc005084d024e00281868123001417f408b800a0bc2044c0050565021e002813e8103001409b407b800a1d6a03cc005026101d6002811c80e700140814071800a03ea037c00501d901b600280dc80d7001429d4069800a0312033c0050b2d018600283a680bf00140994057800a02e2027c005016900fe0028220806f00140574033800a029a017c005012100b6002822480570014040401d800a01e200ac005005d004e0028536802303e407f8364801f00741e94005800a004454c8005001a003a008c2551521003e54a80111532001402681f700660c2428c80531526108c042858115320014374804d051a01ec28980ab04261b7c2a4815f01e6071c39f80270c16010c06840079c36022a002c007013a339c65682db002a2a640028db51c8a004c54a8011010a37242f0830901ae06f401f8e1b1032003c69380ad0e1a10ec100820d113a16640bd81af0186015a007c09d19ce32b416d80131032003c54a802b15220014003809d010a00fc01b8e1b0bde32646e481bd002a36d406b8a990612178421185811c8a349c386843b0402083444e8599005a13e41b58177068204bc027814309a229d40f184b4805b381c00285e1002a36d46e480d71456027454a808500562a4401f8e1b1c461ba42118e9500be0a0411f802d04da16d475380c880bf1a3c40787e4806f00dc262886480572a6417c80328027001c441800f0d1e254454b801310ca24c449c880f0dd2107c195888312a218640da84050d320ea40d284a480272a5c25f8ea7152237245498005037a178469380070bbe00546da8e4503e6004c7028e1b017601b4015870c801f349c0028cad1b6a005404e8ce705b62064386843b0bc2372406b85290362110c023805f02b22a540078a9280bf00540028db51b92)) (q (ReplayFast.packedGroup 5 0x32b40058e9503ea004c00b8009152217bc3d88a93094e30a40858db51b92035c67382db035a33f464c82a909c21dac263843b0bc214a4102832308b6011c0038423001a005400280610066161454b80b501120004008854d0132381c0f68e1b001e0d547118a75039a006a003ce050bd61614180801e800b00642f080131526129c0018cad19ce0b6c0d68cfd002e2a4464c82a909c21dac26385ef00121ec4614810b1b6a10ec6e480d70a52001c70d80131526129c0018cad19ce0b6c0d68cfd002e2a4464c82a909c21dac26385ef00121ec4614810b003236d421d82050646116c2f08dc901ae011c0058e9506022a5c01f8dc9045600646da8013002e000c54885ef00121ec45498c29021607d40058e95195a00ac04580890a9a2a547038005084617ac0f680111c460264007819506aa29d400dc0251c8a033200cc00b002e2a444fa8033002a12bc3748a97005600642f3805f0c3e006c0178075127a20f403380af006a07fc43a81db039d006e00a80190bce005c548805f006612bc30f8a97005627d437481f5152a00fc26d808b01660cac2a6801d08be009a00cc211152d002600b8a910dd2005401981f500161a3c1058019095e059434689f500ae013c419806f0a222a5c004801b152a008401b89a905d50086049809101e6029c016801d139e06da00dc00b00ce26a403840198016006454a8003195a08140098ce705b606b454984a719fa005c5488c99055213843b584c7064636d42218e050bbe386c05d8e95003608bc1808215003f2a542ef8e1b1c0a17ac7118039004a09dc0078a748033004c00b8a9100320214374820b03ea20942a680b7152d00665498005152d005e0098a9304f207d454b801701122a5a00bca950846137c000400b952e0224005400f952217bc6738d2703e20cd2005ca93152a002c0028a968017027454a858d010a15440fa80a3152d0016211800080072a4c54b8005152a108c001400581122a5a000c0a30032002c0078ad901e62a6403b80050002179c00880171522027401f84f90612017c010800115221ba4184801f0ad2082c3f288130af602c4061891f024201e2010c33b13560c2402c807302b6015453b401983ea028a007c00f03ea028a007ca99000a002c2298011013a13e41848089001d0016008809d1532002c27c800d061214e4002814308aa022400740059532003429c8011002e2a4404e800b09f21ba41848125042608c417d808f000a022454c8011002e2a44005809d15b2028c03b803f09f20c2454a880909e202944c480d900b20cec10b8211095e03c42f3806900e60db2002c089152a20242c684f10a7a) (ReplayFast.packedGroup 2 0xa970146004c54984a7000632b467382db035a33f400b8a9119320aa4270876b098e17bc00487b11852042c00c8db508760814191845b1b92035c2f080470a52002c74a80011b6a372406b85e10942003c53a40018b0a0c0400c8a990006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000420088040000840800010000000000000400040a00004200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000420088040000840800010000000000000400040a00004200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000420088040000840800010000000000000400040a00004200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 58, 77, 79, 86, 102, 156, 175, 182, 187, 206, 215, 219, 229, 234, 250] 0x4000420088040000840800010000000000000400040a00004200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j17.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
