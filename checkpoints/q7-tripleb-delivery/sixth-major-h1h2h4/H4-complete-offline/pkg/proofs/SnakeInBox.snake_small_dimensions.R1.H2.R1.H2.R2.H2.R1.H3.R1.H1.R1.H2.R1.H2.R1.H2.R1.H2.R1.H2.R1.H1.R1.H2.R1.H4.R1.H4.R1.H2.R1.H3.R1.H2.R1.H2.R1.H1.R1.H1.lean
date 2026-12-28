import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe16c2781f) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d432835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc5788f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023fc70881)) (.fork (leaf 0x1662ac51883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x103153) (leaf 0xb7d68236)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1a432845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xc7d8830e)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a631461883)) (.fork (leaf 0xd619431843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0x10a177) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc48831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b435865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a224446889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc6d8d3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x107147) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1131ed)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045f8bd)) (.fork (leaf 0x1021842e821) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c4578ad) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xbcd722e2)) (leaf 0x17e2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1be27c4d88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f636c6589b)) (.fork (leaf 0x18624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba354668c5)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61d439853) (leaf 0x130830))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619c31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13a26c4681d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be3746d89b)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x1a625449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc4581300)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a32c6284d)) (.fork (leaf 0xd219c32849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1962ac45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11a804)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be3646b897)) (.fork (leaf 0xea1cc32855) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2c45782f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023c4768e9)) (.fork (leaf 0x10d197) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x123816)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021842f85d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1942a845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1b43582b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e2444788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb9d6c236)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ce35c63847)) (.fork (leaf 0xda19422825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f897) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62dc59833) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c436869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc9d8c240)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43b839) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c456891) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1422744c821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19623445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb1d5c2b6)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c32863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c64859)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c4578a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4e01c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x202384688a1)) (.fork (leaf 0x16224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11d88a)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b234464889)) (.fork (leaf 0xee1bc34867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722d459835) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x114195) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcdd94242)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1c61cc35863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63746d89b)) (.fork (leaf 0x1021f42e83d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3382f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12222408809)) (.fork (leaf 0x1722c454889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc658523e)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21c434865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f4768bd)) (.fork (leaf 0x14e29451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb5d64234)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21d432855) (leaf 0x1328b4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1be17c2781f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22844c889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1942a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19a3144684d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023f470881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb8d6a236)) (leaf 0x1722dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219422825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f637c6d89b)) (.fork (leaf 0x2022043c871) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622bc568ab)) (.fork (leaf 0x16e2cc51833) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x108a0f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x120810)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43b869) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a228448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1ce1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xea1941a825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045e8b9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1b62744d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23646b859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1c2344668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7)) (.fork (leaf 0x1161a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x116a2b)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbdd742e6)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x10ea1b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x10f1b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235462855)) (.fork (leaf 0x1e61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x10e195) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121892)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe61ac31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0x102a03) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459893) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635469853)) (.fork (leaf 0xe21bc3582f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x14620c11803)) (.fork (leaf 0x1722a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce38c63867)) (.fork (leaf 0x16625c49883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11f80e)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1121fb)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xb4d62234)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ea1d439865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023c4748d1)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x10315d) (leaf 0xd45a1246)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842e859) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbbd702de)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x102139) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4781f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f636c6989b)) (.fork (leaf 0x18622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec59893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1541a815)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2744d895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021e434859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b43284d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1d239c638a7)) (.fork (leaf 0x13625449883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc357f2fc)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da334658c5)) (.fork (leaf 0xe21a433865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19623c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb2d5e2ba)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2c45788f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd259d338)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18e31461883)) (.fork (leaf 0xce19431823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23646b859)) (.fork (leaf 0x106a0b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc54831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466851)) (.fork (leaf 0xe21b435865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e639c718c3)) (.fork (leaf 0x14224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbfd782ee)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1be36c6b8d3)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xced96242)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x10f1c5)) (.fork (leaf 0xd219431825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x109159) (leaf 0xc758723e)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xb6d66234)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d42a835) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd5da4346)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2781f) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d42a835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3346284d)) (.fork (leaf 0x1d21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc60881)) (.fork (leaf 0x1c62cc51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x108153) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1a432825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2744a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc8589310)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631c61883)) (.fork (leaf 0xd619431823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c4568a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3284d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x79072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c718c7)) (.fork (leaf 0x16228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4e821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3cc738e3)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x103e00260))) (.fork (.fork (leaf 0x109147) (leaf 0x15a29416825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1161ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x122894)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842c851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e638c69873)) (.fork (leaf 0x1762744d893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646b899)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x85)) (.fork (leaf 0x1131a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x11018f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbd5732e4)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e25c4781f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x10d1b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235462895)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2ac4582b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c64869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x121812)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa33462845)) (.fork (leaf 0xe619c31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17a2744d81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3746d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762d4598a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12620c09803)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13625c49883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc4d82302)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3346584d)) (.fork (leaf 0xd219c32829) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4561234)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c63897)) (.fork (leaf 0xea1cc32835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c45788f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x110197) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x123896)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1021842f851) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f63cc718b3)) (.fork (leaf 0x13e2744d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac2582b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c470881)) (.fork (leaf 0x15a29451825) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba15429815) (leaf 0xba56d236)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c4b81f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b634c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c434851) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xca58d240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744d895) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021e43a869) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x640a813024043084)) (.fork (leaf 0x15229c52889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de3a473867)) (.fork (leaf 0x12e25449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f23c)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a23346584d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb255d2b8)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439835) (leaf 0x105603262))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xce19431843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646b899)) (.fork (leaf 0x101177) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5b036)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbf57723a)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d234464889)) (.fork (leaf 0xde1a433847) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4e899) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0x118629450))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea35462895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3345686d)) (.fork (leaf 0x16e2644b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xce595242)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x10e1c5)) (.fork (leaf 0xea1a432863) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63746d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62d459893) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1d22c454889) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xc6d8623e)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346284d)) (.fork (leaf 0xf21a432849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629451883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb6565234)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21d432835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc5588f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd5da4246)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10aa13) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d432855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3344684d)) (.fork (leaf 0x10a169) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb956b236)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1b432845) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f637c6d85b)) (.fork (leaf 0x20220438841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62dc59893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c69853)) (.fork (leaf 0x1021c437869) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b45582b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x120890)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c632c61883)) (.fork (leaf 0xe619431843) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43b859) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c456891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ae354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e88c)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10f1cb)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1c22844e899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb155b2b4)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439865) (leaf 0x131832))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c32863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x87)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023846c8d1)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11d80a)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x112a23) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1111b3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622b45288d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10f195) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcd593242)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xe61ac31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x104a07) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c63867)) (.fork (leaf 0x16626c49883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11f88e)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f47d8bd)) (.fork (leaf 0x10e1a1) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15a2744688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb5563234)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1be35c63897)) (.fork (leaf 0xea1cc2a835) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x10815d) (leaf 0xd4da2246)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1021842e851) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc39867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20238460881)) (.fork (leaf 0x15a2a452825) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbc5712e0)) (leaf 0x1722dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x104139) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744a815) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1021e434839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1de39c718c7)) (.fork (leaf 0x16625449883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc3d802fe)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x14227448821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb355f2bc)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2fc588af) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023c4778d1)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd2d9e33a)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17627c4d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x108177) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457891) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e234466891)) (.fork (leaf 0xe21b43584d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c718a3)) (.fork (leaf 0x16224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f89d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x10e1ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xcf597242)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1151c5)) (.fork (leaf 0xea1b434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1021fc3783f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc59893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x19222424809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc758730c)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da374668c5)) (.fork (leaf 0x1d21e434865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc78881)) (.fork (leaf 0x16629c51883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0x11b806)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x820fc1e83b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd65a5348)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d0c3834449827604f415d4447947228bc2704443914e22ac15c4441953608bc573822a887f2a84471825f11cd10f61b7836b056d10ee1b98371056d10e62008405086f22944af443586a20d5c15d44339e923d621c7c38f1b0d10c61c78d84885f0e3c6c1442d871e3602215c38f1afd0bde17b8c9c88530bdc64d442785ee3262212c2f7192d108e17b8c94863b0c746474421863a323220fc31d1915107618e8c8888370c746434325864a31c220cc32518dd105e1928c6c88270c946354411864a31a2207c00b18c110361bf8c0a88170dfc604440986fe301a1fdc37f18090fd60c08be886530ca45ec43e386522f5a1bdc37b17950e061bd8bc886372eec1c0831b17590f7e1c08ba887ab2a4c41c43cd952e17ba1e2ca930ba50f0e54b858e85bf2a5416f40a1952a0282049ca910125011e548804687830bfc24c43bf8c4a29b43f043bd897e0eee34e870a874f1c3c34686e4873b0b942e288b30b750e6e6cc88491b350e3e6bd80011af90e2e54f8051069a01940984041825a0104099438783521b9a1c2ca9d06560184199437d8dca2c94371432797c22f8c048c5cf01222a82192cc6505ce319a18ecc830d52321218ccc7315c631d2183cc9f0d8e328217bcc9105d6324a0c1cc51189e309456e8c26821f043c61d400b8016312c61d82f500160c8c1bf8c4b03062fec6058c1d00160dfc0c08c4b030631346198c35184a309c60c8c09070a2fe217acc0f15b630420c1cc3b17e22b445f9400b870e060c1bf8c0d06462ffc1be8bef06522f7c18382f706320c7419282f500163d5c7aa8b6e8017002c5be42f585ea2e2a192c32517290c7618e8ba286330c645d942f785ee2f0a183c32717a1060e1bf832303020ca41bd8c211846303c6088c0b17f62ff45f88beb17b22f2c1c5831b060e2eac5d68ba71736060c5cc438b9776046c5da438786fe0c8c0c08c37187230946138383183a302c5fe838597d22f845658be28707309c6128c0f15ae30421c0c381172e0b745cc4381860e2e6a1bfcc0105d2300a191c18106fa2fb20c0c37f07020c8c18d8307177a2efc5db8bab175a2e9c5cd818117310e061bd8bcc86ff0ca45ed437d86fa0dec1938bce86fb0ca45ee437b978a000c5e3432997a60b945ea432785ee0c8c5e042f786320bdc5d84319863a0c645d0431d864a0c745c94325864a0c9c7aa8f5316d90c9e0058b7a864b0bd45c4432385ee0c6c5d742f786320bdc5cf4319863a0c645c8431d863a0c8c7a98f5116d50c8e0058b78863b0bd45c3431b85ee0c1c5ce42f786320bdc5c7431986320c6c7a88f4f16d10c6e0058b7686330bd45c2430785ee2e3418383191e9a3d2c5b2431980162dca183c2f517010bde17b83071e9e3d345b3430780162dd217bcb8305eb2a545bf400b95222dc2004c0091646002a179c0091642002a178c009163e002a177c009163a002a176c0091626002a003c0091606002a002c005157e001a175c005157a001a174c0051576001a001c0051572001a000c001156e000a173c001156a000a172c0011566000a16ec0011562000a164ca9715262aaa15dca9515222aa215cca93152e2a9a15bca91152a2a9215ac00b15120022159ca7900150ac653b800a855f27d400542ad93da002a155c85d000d0aa642d800685432164003428590ae001a12fc855000d0976429800684a721440034251909e001a127c84d000d093642580068497209c0014249904a000a120c823000508fe4108002847b207c001423b903a000a112c8170015088e35d800684431adc003421f8d6a001a10ec6b3000d086e358800684331ab400342178d56001a10ac67d0005084633d8002841f19e400141f98c06001a0f9c601000d07be2fe800683db17ec00341e98bee001a0f2c5f5000d078e2d88002838f16b400141bd8b56000a0ddc5a7000d06e62d28006836f168c00341b58b42001a0d7c59f000d06b62ce8006831f166c003418d8b32001a0c5c597000d06262ca8006830f15c400141858ada000a0c1c567000506062b2800282ff001c2b1800482fb001c2b0800482f7001c2af800482e7001c2ae800482e3001c2ad800482cf001c2ac800482b7000c2a9800082b3000c2a880008257000c2a680008253000c2a58000824f000c2a48000824714e400441198a62002208bc52f001104562968008822714a4004411189920022086c40b0011042e204800881f70bdc00240f985ea001207bc2f3000903d6178800481e30bb400240ed85d6001206dc2e90009034e173800481970b9400240bb8572000205cc2b7000102de15a8000816b0abc00440b3831a0012058c189000902be0c38004815b060400240ab82b20002054c0bb0009029e05c8004814702dc002407d816a001203dc0b3000901de058800480eb02bc0024073815a0012038c0ab000901be054800480d701dc000406980ea0002033c06f00010196035800480c701a4002406180ce001202fc06300090176030800480b7017c002404180ba0012017c05b000900b60178000805700b4000402980560002013c029000100960028027000d008e0028025000d00860028023000d007e0028021000d0076002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2aba030c5c30c7500e63948727155d00de43082b8805b232401640358d460ae2019ca9d047e00b6430895a80573c5c78c855514622a82014c91f12320b22013c9c7139a2aba00dc035006e2a740198a9900be018401c8003005600b4013802905ba006c180813509be2a8c29f8541153e0d34292834913d221240f1854d0abe26ec27981cd0a29078e54d898b03c5145627085151535137e26f8a9a8b6b0d2454f44df8052009c180802d00662a6401b8a9d006a00ac01c806104ee2a7c1a68525069227a442484df0d3a159c2af89db0921137e0168037153a00ac26f89db0921137e016830100c2009c01980390052017c00d8135153200dc54e8975005609dc0f3800309bd165e4c785968b63335c67645ad9a4608e469244df8542290c45e85ad1666079426f89048b5b290c47f8849069914be423852b920a2ccc47f4301803600d401b8a9d00662a6402f8039000600ac016802700520b742958aa30a7e150429a85ad043a1a3434786c30ada13cc0e684e1060214bc0488201041a2a6a180c301153516b654d8a9f0602264c1ba81e289bf15a41644375896e123a0f1ca9d154614fc54c89750a5e0a8404885410a6a078c1ba8a9d0a7e0a840f18535153215ac32d82c90b622a74415886111150dd629981d906ea0a8454e823f09aa0794164882b10c2222a1bac2b90d121a2c2d682c909e607942e4820109aa2a84106837509bd16ce4758aa08b6316b415c41e38bce078c26a45ad8d4608542d6859c849327a4247423f953a08fc124888a8b5f185446589608b5b27a4247452b8a562a6a2d5c47f1559169e14f81368b2f20342cb452b805214ac015829b0ad915c625b848e8a572a7c01480331532017c013801b006e2a7416e83011326100429543bd897a0ef22b7cf0105de3c0a13bc7e90fee0efc13b452b92ea15ba1dfcaf904dd0c0614d8136824b07b429540a19d9a3b3c4e989d50591006e016802b006e2a7400d89db0921006e05080290056169c014802700be04942d0802d00c2149454f834913d20d341808033153200dc54e8975003600d401c800305ba1fa4361856b100214d42b8821d03de0a84164816d077e16ac55181c5013e13dc100821309be0dd42d145ab9542170c418888b10c20ae410782150b39169e567856c8a831fa42a045a5859220c447545a3931613521dfc84905ba00441df874d0a96131c2a745a1959e04c22cfca1d169e288a2b8ca9d12ea171c2b84301805200cc01b8a9d024a017c01c802b004e0c0456780a1813e0494030801f003200b40138011001a02822cdce111c4d14f674382ed1d110296791859a8143029405042e196221382052c53d014a1314170459d8ad2163c4df45518aa23cb22cdc5511e55166636086a30a31165e5338a7c8b2b1bac37a86e68b1f2a7414282a9111115c62e085368adf1fa436188010ab60efc464854a8adb09c457b826c8ad72a643f4860f0c7915a654e824d049e222210ec6e1043a1b7a2b3c9bb16c626fa150c1f305420b222b2ca9f096e0d2a297c52f1531158e30585ba8abf088c11086dc8a932a7c25e834a8a5f25d42a4854103cd049601a8037006600e4015802d0052000c04f81250abe158c5518a9d153225d429781cd04d914be54e853f15321fa436185350dc2087454f84050c3618f40f782c905422a8c42284d511fa2304452848d15422a6c27b81c509bd0a8654e852f054222222b1c55f1546049401b8033007200ac0148a9d0a52073413645619546144c293455f805600cc0148a99024a00dc54f8401080a2a744ba88bd0ab609b457b82708abb290c26a851b03e60b222adc61b14da257a297c1f30a5d156638786870dcd155e3888715155d11d676684751d9d155678b85071e31154e48d8aae8aa33c9c1788f288a9f2184464882b10510c061808a988a9b085c10c86dc8a971d343a582b88a8b23142a241e783ce2a622a4ca990fd2183c31d45478c2a18ea299c1d904d90c064ba85330fd20c022a2c8c3057115063fb81cd04dd14fe4ed84908a731c0c5a287048a672a6413881310fee079e31d8b370c71006e29c8533013e00640158029001a0284052801b05c2079c0928061005a009c2928061003e00b4013801105be0d3229ec34d0a4a0b7e42482de83cf09b40f382708a732b3c299802b005206fc13642778fee09da29bca9d0a6a1a2434682b905922184415888a8a6b1b7c5a286dc8a6700cc01c8037153a2a6404885288a63114458484528a4f2a8c0e285268a5f097c164452d92062d7c47e452b85560b22294ca990fd20c02233c4671541149e27984e08a4b2a7c1a68b0b06910d361a68a9e813f027c54d4523905e222a180ca9912ea186c31d42fb86020bec15b4521889a115405884710575118618484608a3f160438986e68a3723ec12889008a330b9c39c86890d09143e5178a1a8a171c8c393846489f70a040e6827289f31a8c3814277837e09da26bc84711f513564818b531201133e360845a899b298451689d914f5132e5518a2116c22872264ca99011a0a0408044c7933a267c15c44c383be069413644c194862a8a25cc63f153112c628984da8927261c4c48aae891b145454d44659216119223bc37706f20ada234ca3f108a27344dd4467887e239c232c90f0591118e3218a9888c30c1415b445b8d46267c34244598e1a) (ReplayFast.packedGroup 6 0x18ac6b5441d8c6e35e2209c431082618ac6b444138c6e35da1fdc42f07f618ac6b343fb8c6e35d21f1c42d07c618ac6b243e38c6e35ca1efc3df084e0bd463d841e87bf0c1c65343818702109420e841318f10e061838ca4864f0fec305832707c60e041ef86408b0b16140228a988e3f3bdc25f8ef88c7f39ac734863f1cd20fac735463f92e22a82202c405153d0cb602f8a9d027a01940a78a99065a25c431f44df921a242426f84648a9b153454d45d385ca02742e9415d85ce067c0ba815c8b770b942df85ba8bfb1c3c2fe45ff8e2617fa05fc2e5017e027403c45f985ca17e238dc0dd03aa0a6c0d282788e330b9c0ce817702b9018654c861300c1165e00485968a9f00042a7445b85ce116a267c2e7099d0dee1428a9d05520dec2c7439d8c4e1cd41ce463d953218f459784628e0f256c59d89628a770f6417984a90a7516862d081348b33267c2cc40bd85d202f2270c4e11545136e26d8aa289c7138c5514701800e206a1d0c3a115411bf6000882885df0bbc4fb46fb85e2297a37cc00510bd1bde179853a8203040454c463b8c762a6231cc63915311bd631e8a988c130ba430446db91d22a8236bc8e515410f3604f83cc857b000415e46d591ce2a822d4c0030b510bb6176899a8d7f224c54e46bd85ce05721cfc39f15410e8e1d18aa0874b0e9455043a987522a8220ac2ed08291aee172807881fb03f454c40ff81fe2a62081c10315310cae1958a9c8d730b74018406d800601b2342c2e70d0908a61148a9a845708ac54d422d845a2a6a1a3c347153d0cce1998a9c86630cc454e46b7865a2a7235ac88915391ace4458a9c8d630bcc53d434f869e2a7a1a2c345153d1abe50e8aa28d5b288455146ab801229f2353ca1915451a965118aa28d43287c551467b94362a8a2c3c4dd1545150e17285ba882f00242a144098e2a275c371437b96aa223a022c0450b0e2a7217ac41705ea31646288c4f08120bd462c8183189e314462d8663187630fc615837b181e037c608440982862a6217ac67b081230ec17a86a10cf6031c1bd8c2d18260fec305832707c60e0432083df174a2b0c5d346a18cf62a646138c2b018e0dea17acc2518560bd41bd40c7981e031c608469f837e1a6e14d82788d2b38fc0148e408d270c3418982b68d232a643f385cd097115ae54c85830ad51a3e4ac8b5512bd024e54c809101251a0e668871719a51a06004854287771c3c1dd421988b2086438982c88cff24844938aae8c8319045dc44098812310a015c02b1e3919f60158f1a8cf710246224327864e2f92305c60b17e919e64468a9c8c0703840e586028cef080c57282068ce705a43394675864210d418f8169089619ce05982048cb337b41ac8dee8c070b941b786028caf38fc4888e408cab25d4016895b10c60ae2328ca9d065603c4196464385f20c3c4ad462b9ac20a8c6af45d19a66345c687432f865e2a7225fc4bf153d15ce54e833315820cba258c2cf0741103e23b84e48817037413c43f5945e28cc55082cf08990ed6167850508990e0e4868909155d0dfe45488ad09622a8a1a5c5cd0ba2041654c810515820402192c2cf09e211320f0c19904fe09d20efc1e103be0ada191c19904dd0c760b6834886330ed44888aa085ef0d2c54f418189461132087c2dd0ae5042645988af057103966f683691bdd002e18c864305ee0c741948c81064a102c1fa800b03020c8c1bf8c61189e318c6078383021230446078c51189e2f845f180e50c562a62084cbe917fa043c6078c4f02122fc2087cc0b17f2302460f8c33021e311a1fac3f51832103c0c18c2e8817103c0c1840b186631240058c628c870c1c6554319997a32ec32183191959190e1948c7d084210a420cc30719510ca620c864308123124194840b1869190e62f8409188630ec62e8c5115be313a204c329186230bc1c1837b86363052194c31b07ea306a18dc4090c861944194837b0c820c6a328c32717cd190e3058bf68c832ed402c8bb68c6f35b40038d6e8c6b369c0028da88c6736d417c8db68c6339ec4c68e7889eb3bb42538eee805700ac78c84f51e2d00ae0158aa28c5f3ce41798f3a881b3d040048f4288170fd460f840d0c160c8c5fd43f5881618bc19383f48c5f182c5fc432797c20c9c54c808f17c5183611a82030116021c550896f1531089e1138a9a8c172fc404f8bf28c0f313c62886058cde19a41644603810a01e2300c2e9057517fe2be86e68bfb1a74384430380020c0c16282bc8bf7171c3c144799d9a11e476745f99172170c2dd45f78d52027c11345f58c16183415c44f989f20ae22f7c1bb0591086638182190e0d17b65518a1916b62882117c22f153517ae037807304010f0625b83c08bd30f6c54e45e58cba0b222f1c1c103860ada2efca9d06660e1422a844d01f202c415d45db893e12a455645d98c822a62083c449057600fc08345d783aa069414d826c89fb13f411b82028ba7070c03c45cf894a1132238c47108e60aea066c0c9019a0ada2deca9f06962b141a743159132228c16442f9862a2a7a08cc0050232045c17c45b9886a0cb22dbc8e31541157e27884e48aab241409288fa8a9b089c11580ad0a8308d415d451592c22cf44b144df8e3e2aba1a4c201158e0812180c497161e124202cc059153d08fe54d84d909a6089a0f1c6710ce6))) (q (q (ReplayFast.packedGroup 6 0xaea0dac1b9036a18e2382c70f0d3a1c12129c2531371223e27384e4911b0664445c4a509212226521885090fb0d7c15d48798a26139203cc09d00f1217e387868d074e2ca4373485d893a2ab240ec2991039216e38782c890b30b9c15c48579dae3b6423a8eb91d810e0625684ff0ded0c6e70f8e331c91060e18d8183070121562198045064d214e6fb84df9b9a378207ec10100be03f20d9ccd10366334a176c4df05da2aba428c4650a56135442285e10591213e34e89c104461c2a426cead1d81212e20c8428908305ac0ff483f89e613920f6c1ed03ca1b5241dc16b08a507ce2d981f30b6d20e6188830b056d07560ea81d7056d072e0e481cb056d20de04d80bc906b1a2415c48339c2e387a416cd8905a6362a1f7ce6907de39aa237cd8905a2362a236c46f08d920a648281ed11f5209e144827d15590ac63438684844b08941588aae904b1a1415c48239c6e3932410c30f0f81207e14f881d834209b240dc4b709310b6e16d82bc8a670a6c29941af8dbe06bc3724819967e1b8240bceb1102b3b1476b481386320aea408c7910c6215443a48419014a10a2236c46d1559203e36086c50571202e6808d169013000415c480795322a742bf86790f7a06e459685d8900b09b457482728377160433c81bb0dc115d62ba810e8b4b2a8423384650b9616923ffc57f0cba17623fec465059220c436d47fb83321fce25283008fdb2a8c0e687db89ee161a3ecc5e70a851f5654c897d0b061f2e54c85cd0fe218ea3e1c1a1091d1f060d084bd091d1ee63f487b88f7f037414d812c8f7b06e40da86f48f771f943dcc6c30fc1141e278850682af1d343d887af0a9505560ab815515591ede2bc810e8d9f1b3c36682b88f6b065415b47b3853209e23d8c6cb0d920ae23d7c57b021d0cc635b8b0706611eb654c85c90cb612e23d5c1d502b91ea614080d1037e09e2048c0911531141e283867a8f4f124457784988f4b0b0c15e47a3858e0af23d0c08d07411e7e25184908f3b00f40d186b88f37187c2a143ef87de25fc55044cd899a25c41f58aa0899b25dc54e424b8482092c4dc42d185a220cc54e43c189460f021acc35915390bce4b982f30fe613323ccc4a305fe12523cbc08902011e567548ec28f273aa475e442d9d3639bc21647539c8a39623a2ce1b1c691d0e70d8e2e8e8337cc704473f8736377239ecdc91bb918ce6e48de28c5718ac31947319a5234f2397cd291a851cb62118d128e5733f4689472999fa346220dc41b19d903260648cc88e4f32c466447238192330a31accb1198518be21587451cb510ae21587431c8d10ae20e87411c61107620e873f1c3910761f1873d1c150f8e1f187311be90f8e1cd86351bbd0e6e1cd83e3083a10ac6c8439b8736372a1f1c5f307c61cbc6aa45f38baa1cb469f45d58b261cac695459388461ca468a442388461c9c67f442388361c8c677441b860e108c66c43078192106c66240c988220c1c6594031801e003416e805505f600c203cc2e50192020c0eb80788ac723142e082e50e76179c2b1456f8fe60bcc4bd89d9146e29ea28eca730be513d65398592898b29c441d440794e21752171c40705c5012e262804a812b147404a431b86361d4a1c0c31b187e0e043178c5688230c6c208856f188100ae27a802a8e8f1d1c015474f89ea1d3a3c8c7470e9d1e3e7658edc8f1b3b2476e478b9d963b6a3c4cec91db51e1e7518eb68f0b3a8c75a47839cca10c23bbce3d1ca51dd671d8e528ee738f472847719c7639423b7ce111c511db66f48dfe8ed737ac7004767884e37521c7cd49071d1d966a5838e8ec7347c69a475b9a4234da3acccf51a111d5e67b8d0a8017002c67247558016338a3a9cc3f08210c6e3a9831b182d1d4e6098c2c881b3cc420644299e5e1032210cf311e6910667978f3485eb0bd466643df85ea332a005c2f50016333a194c3df19690bd63a984190852108417a832918fd1d4e1ef8cb88ea30f7c65b440d9e6610322a8cf250aa100ae78a802a8e9f3c4c015467d9e2219f23a4cf0f0cf913d677584f48e8f3ba427a46419dce1902318cee50c81182e770860a886339dc218442f9cea10ba29ece730a7a18c4740453d8a7a3a3a3a2ce430e8738b43a0ce190e7f381c39ecdf10e63376c31ac39b1b8d109e6cb8426884b3654212441f9b26107a319cd8f08390e6e21586330c6a36341cd8d9c8c6b18d46d546338c6636e21c7cd5d071d104e6ad84128c6f356420943fb9aae0fea315cd5307c510ae397842b0c6e35443158d628c6f18dc6b8472f9a761cb6693872b9a221ca667d872799d61c8e66a84239982106e1838cae882331541c043078c5e0c1c211841b18ee314c2084307860e328a317cc3d0adf304c6144327974e0c9a219cba5064d1036219840d0c5e3cfa206c40d1e8d10ce219856f0c5e3cf22b7c40d1e8913d62b78eff09ea3bd22b7c56f1e1119063208efd09ea3bca320c56f1e0d182e3058efb09ea3bc2305c56f1e0910c621886311d0910c629e8e92885f10bc3188e82885f14f4748442d885a18c473f442d8a7a3a32213c427085a0e6c6d2442d8c6a36ca213c6331b81109621284270736368a213c6351b6110963198dbe883f107c212839b1b41109631a8dae883f18cc6de441d883a107c1cd8d9e883f18d46d6441d8c6636ea1c7c38f083a) (ReplayFast.packedGroup 6 0xea49fc7350b8a1e6a3cec3090f39224618688908c4322fc31048e5890624fa1f3c8e515410e061f3838086630cc454e43c5811e0f121eac2d307a91c9e3a8872694df25bc308895e8f2f1e5c54c4a5f813604ca47ac9c111ea26fa52ec6a9045e0a6c54d4a5b94861a9252cc13515b204ba4f9c29f13e5295e2c18535094e0c0252aca6d1265294e51786a0949f12cc25d8a44949b29b44a6446188c2292e251849088873984217424188860ae41208904948f22ac2f384d4948b0a0c13d8aac948303745204103953200f40814a418186037c21b8a988f471e8c15b4a3f84a60b2234bc697056128e6227845502da129c36f4a3383b221e2518c1cd0502080a511c4010795038607086ba94430a6c06e8401026510de4b78436943f035406c82b686cf0fbc3c2436386c60d9c55643b98772195c5504a1d918210ec550898b12de257a50dc133158a04da039c06f00e6080a082ca99010e041250cce49142f23dc72e853c94270bfc4f1864280fb01f40548202814701dc05182028a9b008c00c8a9b05361532504ca9909722c942ec485b8e26216a501c0230032150404d80bc906f008c01080190a8220da1dcce3f077239024fecc510292313a4f8c07713e10d9e6f683671bdd0d8e6f78ded06c62a7a1b3c367153d1d4e3a9842c93ef371443a8dc293eb24cc01bc863006d27ce02b812e93e3028c10049ef92de25920a1c1430cd22a624f6c29b0265065e0c98197056d27ae2c187f70dbd01ee0ff807b040927a668b8d2c91bf160c46f42098a0a023410448559532309c42a48178c6223cc40b492d9dae18c230ec61d1259278e4b58a9c93c3258c59c8958913328bc44c49df91322a8241bc449106d15061198540891b3c842468f1e917722ec45f82b8937b069c0068309007a26f24eec03d0655276e28282cd0a41233631289cc90bb128442e465181de03cc3288448805b25ac45888cd005a0ae24e6c8bd13161a3a4e3ca990fe226da4e2c405117a1a3a464c8b1119126f615b80cd0d71043e3628577021d26de54c89750b061bd24dac8b112de256a2d5cecd1d9e11e42d546b7953a0cbc58286b68fb3131c3ec45b9953a128c2dc44b1899a25d44b78a9d09622a8249fc4810576274c49f49b1899a257a4d5c8f31d61269e016895b1337218c2a543a5960a0e924ccc5c90591265e25e8798932b18a431382b8932704b4569812e931f027c47d498d897e12dc52189c2930b0bfc54f43a995420ea456483a2930713344ad498193862d0c4de497f80a216824bbc68d059125ce55081ed0b7502463f385cd0c75023e047809092db16d41a684bf109226e24b3c0510575253639b8a2f144916e654e82ff0b710b4641782d103022a7249fc003059124e654e82cf0bbd08b642386fc84532a6c1168acf045124de14681fe9267186c496c97512b524ae0b2844c924f0fa449149258572131c42388610df914a654c85830a511f665218a2480e304c4038812c8c4318843ec45e58cb61792491ca9d059e128c19540af83fe02bc1014921827e0504556491b81f60aea48cc8010f75137655184f109b9245e25183b48d171a2c44bc4f3030121564578410902313cc43c4783954228bc44d46d79542225c36b4723886632fc54c8855184e1c8c34185b08e3f1c7c40847478e3e1d1a1f7c3ef0f0510b674a83ef0859182e38f860a8a7b0fbc29e475188661d42315c46f0c550e6e219846f064e0e6c6f1441f88de107a2eac433064e17546a1442588de10923b3c46f0ecd0f7e21983de865310cc19440c9864e10cc06442f588660bd220ec32708de10cc20e8e2e8e7f0c9c219846f0e7d1cb621983270e59164e21983270b250f8e193843308de0f8c7044903864e10cc39145f388660c9c2f9441b88660c9c20d441188660c9c208418388660c9c0c1442388660c9c2118d188eb3002c3ac475780161d5a3c8c71f0f2100ae38f802a8e9f1c7c3a746418e3e1902318c71f0c611e1e74a87868f0b3a543c2442f87de10ba218c3ef1cce10c247bce951d3d23ce74a8ea08c27184c30b82b885a70b441698aa082f305e435e48ed857611c4166844e91d706940d382b691d316b469848e780aa0ada472c6d716a21b52471c0c50265068e25e81a3091d22664b7889891c32a840468505073d198e6288663189d0a660d0829904e907a648781e91201237e3f886de91bb0a6c0618272860f0c9c21983070d0616c246cc35306aa2ab2469c08d011e16da466c863119325ac4ad4207810e08d410348c59bb22a7c6fd8dfd117319646f088b79b863732416cdf71bf219646e1873c8eab15443a480a5117118fe3f4808d1531002e21987550c7e32fc0d988b7001518fe1ef800a836706cc656443398e605b463a4327864e1614219446f88de20b455043ef9cd639a4462863f07de2a72462c3eb153122e679b840c916f0ca417a47fd8ffa2a8245ac199108712dc24d46238c4616343d7404f809e006c35c482b9056210c37e48af98a2050c627425384a62702451c6210c460ae201dc0550075228612f824d120900ee01d86b8913f2a6432e857f0ffe227659686f48cc3197c3308aae8fff1ffc54c489b95420b4444cc5cd0b6d225e59785b2912b068414f856c91270b1c448425d8cf20974359489185b20af21f5c891130a0fac54e489193022a820dcc0fb0772)) (q (ReplayFast.packedGroup 6 0x17f20abca9f158200d454f84d1002e004423b88c106e22a8405b80bb000206340ab89ff144e28ac5028181094605b424c845b067a15cc5698989130e2b1c4ca88c910e621d437184090e222aba0abc371002e004423b88c1031a02ec05b84a3153e00d424c833d0ae62a844b584d1030205b41128001153607b40ab8a0d1192265455441578002230401a8059031a02ec05b84a3153e126419e8573153613440c0816d03da290c0e38a6d132a28944cd8156844b2a84439887110ea16cc371871308c907b6094845b0a962aa20e3caa9153502b654d829b045602b4113418d8d8e2b4201ac03509a202dc25180930301048e25b846a823306042518092821708cc1024095840a0804148808f0c75024e058845480971b1c180404992de27fc2d7861912bd011e14886e0806b005c00a8461153e2b0c21a80b90176159417b834d0da600d420284bb096612fc55c84d309a2136400b801108ee23041b880b70002122436380470ae60124202843502e2059c001818d05760ff402582a30dfe290c061845511ca11ec4e08827141a267c43d827280971c2c54d86a90d4608a408c882711ba29b443d404980920eec55082a30dda012c4b58a6d0a2a1a3c439887513d5012e06184fa80932a844b58a4314fa119448081ed03ca27fc36d887112c5011e55c80bb01722a7c561843505ee12243638565069a1b4c01a8405097e134c26884d9002e004423b88c106e22a8405b8001002a2a644b7855b1582011c54c8aa1038e01244ff8a050302089434740498b062a844b78a4315961a74387818108aa05b44ea86e3138221cc5068962808f0cbc1998585021616bc27a80030e26062c0238049009602541fb809307e6048c3458a110bf20a8c08e85c30b9a0ae40ff816d08b517e63858a9b0d460a6c2fb82b90c2a17e2345c96f12be290430a827305720a8c34544f5954225bc5218acb0d3a0eec59584550786275427a89c110ce2834432896293d71f1444b86e090f72654347468b8d461c2a2d7c96f13fe28140c0895f044b05b430a845b0571071e0e3829b1535071e54c858312de156c0c5811d0b860ae4345845b0bfe2844316868e823b282431c80df159900d65218405097e2ae426884d9002e004423b88c106e22a8405b80bb00022b4424486c7023a1b1c2b98199154225ac0c0845515a600d450684c70d1e258c0e38ad6806b2a844b58a43006a17f4550896b14862424486890f1216119455f88e510b6160435182b9044a25ac0e3896110e605b437142258b6e21c4441887b12c60bbc37082250b5100d648086d503da06f401a8abe823b2a644b78ac10bfa2b2408e85af030225bc2ad89ff0d1e258c0b680df10e627ac13945af95961c4c38486a3057216bc2e18ad6823b0dc45508017002211dc4608ab9080a290c54c896f0ab62b242fe84d309b202dc05d832f0666161456d810b0b0a2a8454c896f0022000c38980470e12012c35483f7044e0fcc08e812304e52b6e53e8acb03d217244ff863914822b3256bc8710b6d2b4e4ff8a050d1e05b422d8995158d0896533822495a3005c00a846095930a6c54d46d3953e005c00a84611486101425f8ab909a6134426c8017002211dc4608371154202dc05d86d309122b2454c896f0c32156c21b896113fe28340c28ac10bfa2b2c0b38173157e086435482a3159e04741134acf82e6059c10c82a3030205b42ff8acd852209ca565caa108ce172453e49999332119a564caa10ae625ac4318515158f2aa454d4ac389a6136454d809b0a9920de0438836958312ac0cc8300957f126440d84bf04a6216c3844abd9536134c26c8abb8136153255cc0bb1571152654f84350a912ae63e08a9e956f29b44664ab5938a0d12559c23704622ab2558c09b14352aa60618aa8943b005c008861114392aae2ee85ba869f2a7c1a78ac505ed2aa614d84fa954f1ce439d82b8954b37b418a8dee820b2a641408a990276041253cc235010e28c2356c50909e21ab23d6ca9914f22c943d6466b8cca19ac0504a978802015435c80ef026123ce6a782911a990bd647982f5152a331a17ac2f519bd2a566688cd315e632fa549cecd11ca3b3a30bc6170f6d2a462e48466912f05ac44b4a8f84fe03740cc869e836f06dc1644a8d95ea07f2545c4bf096e27024c1c3d713050f461e583dd07a22ab22bac8630ae91f6e551843b0fb500ee0cd803a9513170c2a14a8791f62d5c47e4a85857615040458a83814601f403980bc9503077c35e43bf8d06336a138c3bf04e1244e41781090df91ece0df87b29187183c3f044d79186135a2a9c9130aa529fe04681fe94fb11941648845120929ee1ec8aac94f32a642e4865b0bb129de769864092b322f44c5895894eb348c1218d2494e709bc56c827494e302bc15d475b8eb6346c687496d92d622c44b247878dea07bc31d47858502073413c471982ca1c621f7c3ef0f0d10c62188786883f10c43c243fb87f6107a1efc3df19bd23ce17a8ce08f0f23cc3c3462f91e63aca29ec53d1c8a397a213c42d08de0c9c219862e884b109423784271bad23de2128dd28fef10946e8453d8a7a23da217ce63085d0e1e2c2838685230a443fb8a988a4b14944b64a1d88ee28724d3cb4f134d0c2e185836b112529364588a4c8f432a8428287a08a9f2674422854e8c471b14311403b8182) (ReplayFast.packedGroup 6 0xbb440d84a70d862a844b5846b011e0c7410584470d121f940d783a70b49082e14081fe8247265401684390b8a0d14028828104062a6c25b8231046e150407c835b0246082c20b885c863b05b426742ed91e629b446680c71876060c3a882f519ce33cc3ab8cc7077e33c4683875b0eca1d9c3618683115e2a844b5846b1bb2023c702848d0cae385472a8eb914863a9418e8a2f19f2164c6978d470c6e1fdc6f2876b0b361dc41b382ed132a116c0b6828103fd0bb64798a6d1bb22a7c0478e55050207fc057816d099e00b42df8a9b0b5a29e4397820f07f637ec6e68e0f1bc2388c6fb8e371c1a393470f84431c6626ac7248ec5142e1e3c176431d91e6060c3a882f519ce33cc3ab8cc7077e33c4683875b0eca1d9c3418aa112d611ac5368dd9153e023c7028e151caa28944cf8995005a25cc2e28cf915360a042c985ad14f202bc697872f1a8e0fec20988f71b9a37946f0876b118a166c70787711c460d9c71b8e4d088626ac762878f041e37dc7068e1f1c66392450b82ed9d5a215c76086310056154442580a50cfa182c76982179d9a3b3c4ea8a92841f37b46f780e510f907b626880b702d6173a03dc81b15d60dd2004c4d1016e00240b585ce801300d454e8371002e004423b8049154225ac460800100f61b0c23584f5006a2a742688371002e004423b80b702da1134253844f0002230455c804900f629b43618a9f154225ac10b84d1016e00d454e8371002e004423b816d089e02ec05c88c109b22ae4024807b0d862a844b586890d0e083c10a831d016600242028989130e07b455087110e261c541fb846683db10dc3fc81ed1536059c0018a7908e20aec47280f911ea12fc1a741ed86e2230401a8a9d154225ac55c84d108ce27e45138a2b08c22aba004c16d089e1a2418e8117154225ac3438343041e113424e84a114da233454f895f12c6037c0f687110e261c5442d846708ca27e45138a2b0db6240454d81e910d2027c11882ed0012217449083fd13d907b622781170166113424e84a1094e1b0c54f8aa103da119436d8a9b10de08c437087c50e1a1c2c02c84bf068a0ff41be4217932a1a3c4648439005a26244c385430bba23c447c86d50db628045138a2b10d221bc55e82250dc21f8c55789e508c20bbc10b88e489eb116c550896b08d61b0c53689950d1e2324016854311e21b5436d8a27145621bc43682250dc511ae4d3874b1329118605b844f153e02e405d89e50e1201641a289cb151510de386870b00b212fc1a243f7944e28ac249437d88062ab20f6c44d094e113c36180030b021b840f687c5010e1c3438582bb00b212fc07c82f68567228c15c886312c1098637381c796521b9203dcaa91535012601a8a9d09a2136400b801108ee23041b880b700022a640e382290a52000405d80b9016e005c008847706e2230426c84d1006a2a640e38229009200d454e8371002e004423b8001017602e405b88c109b213442698a99153e071c1148583154225ac51789f9140227fc5138a2b140a01ec30a8a89086e271431d809f1312261c11282910fde02b42a68aaf14e6275c363837d02da11342278489069e0d1407c896680f72a642c18aa112d6203c130869708b605b4226844f094e0fdc23082910dc218e411281e880932a7454c8583154225ac02486c7101e1854235863a80932a8454e896b153210fc02486d5121a24242db858300f605b4204837d0dce0acc43687ef09262abc53389e080f72a64226807b089d11ae1488a7280f72a8454e896b087e01242c184a70dc21fc414882050ce601ec24e84a1153e29cc244834f01f20aec0288361068a100c5598a9a88c30ba454f8a730ce6122454d834f053603e413982bb01be014455a43f78686129c3fe885b00061b841488a7300f619cc24482bb07e703e41a7434382e605f43fe4229953a160c550896b011e170c2e685c9101e08a44fc89ff144e28ac50288d704c2116c0b6844d03da129c112834310b508a655085cd011e160c4b5822915421734047858312d62434485804903da05b41be84090dce0acc3f7862d09260e0c5338436845316cc418804903da05b41be84090dce0acc43684a705221fbc31688c908aa080c4b08a070926274411443438ad22412130c2b9047f186401642298df608e454d41ed889a07fc2538046838f134405b816b0b9d055e3f187eb155d046e4cc8aa080931c3c55087131522216a01ac157153200d402c8a9f1572134400b801108ee23041b88aa1016e02ec0008181112e128c0b68499009612fc52185fd038e28045138a2b140a012422d81ed093212fc025805909b2059c0b985ff157e086414887e90d520a8c11f811b04e507b611284590e120a8c54d846514862a644b784d309b2230435485f7045208fc47f81f10236211413982c90c361fa43c385bb03d9071e05d8ab9153e128c02580b7112e00d402c8499097e17f41a184d1030205b400a801708c204641b881571532134c26c88c104c20dc4550896f118202e405d8a6d04c609ac3f48a1d071617fc55e8467038e0aea130c3f30e262b3c38482610d52046c11f43f394862a844b7846508ce1b5c2e482c900a2001412682bb11fe027c2a642258e221c5424941ed8aee0ae20e3c5c9000a0b220c6ca6d0e6e24620abc03500b22a7c55c80bb02ae128c24c804b097e)))) (q (q (ReplayFast.packedGroup 6 0x37845824b15953616b4696431b9bee10bc53c831a96270bac15d4b119a8a1232586c1cd14e502de05b84509617336c4f64b099566080a0b0c16102f12c166fb8a78960707440e982b6960324a410b4aff8f3a3b3a57ec5b11a052bee0a58aac95f316c43954af78cfa029257acdcf1bc12bce047867695df37dc53c8e1e86bf37b41af8dee905b20b453c475593563c343aa4aed9c662862574cd4107f528fe2d88d031a2d1d567628ed70c621d520a9c1531559214e4298a78909f13cc0b584af089917ce2f984ce902b213c51f471f8f1226ac40a871e8f3b120424182ba80a7014c060879c95cf248450d4031807a00c2063c28f07e2031a083c0af020d1a7e06182810d3d2b8e2248a1a8aeb16242ba492b89e624aa56fca37146a2aba49fc5e7127d118623083e30e822b7632c8dc295b70f7437b44eb8a1a13ac2704ad78e7a1d0256ac82f04592b4e0b384650bc2168a568c90f07cd2b3e551836d0da52b064228ac08d57200c3554a3b81360aea352ca3b0d491af60b286bc959b0a6c06e826c95932cac2fe487b90f6216a563c57d0cba18f2561c3bb0592162c10c4ac193a626ea55fc8450a552af6387868d0dcd177634e89d50bb92ae64e88224956b03742994aa98e2615f43704397871a0e5c27146f993a61be2548c61b0a65264665f8990835b06b425c48539bb22a7c54e8dc50cb2214a543c96f0c752646481899094f7179c5434749805619f43a449918d0616c2416cdd9153e373c6f0882c8e432644355471d8e3a1c8416442439a46090c692488f9316259214bc2e90591091e123829709710136286888e8037006c0264a6f88c21d0247ec18b0c7123e64e589d1155d15e630c85790c7523ce7108e32919b274c164484b989e27f42dd82ba8e931544052884a806b3ae476080348df71d2405244e792de2294216446f9546139c28684e088671424226442d8c22262c4b0442b914a262c537442791f21bec4668426864f23e437d88cd11e610b42378327086610ac72c47238df623343914307919a1bec183471f91fa1c7a3a0c8f90e810e6e46686fb11e60e6a2eac6fb119a17523b7c8f90edd166e47c859a81931bec064441d91f21bec46688f30839118637d88cd08c11cb637d88cd0e59164e37d88cd0b25240e37d89028be71bec46685f288371bec466841a83071bec0c145b1919a16c23acc8cd0eb1002e466800b19ea342a2a8c8fd0aa1029647e80a494f323e47064a1d919a33ca4f6c8cd19e11ae647c8e0e809b013435c44e39546138c57d858693d70cf42d049dd86720cca4dfc09b025d0a5e1f5832a828b0a5c0a28a5e87c7233447c86fb1bb20f8a3aac8fd0e9e1d524cdc5ad1a19001e0038aac93331a4c2b8472f8e5e0fea4b9c16503d9259e07d80b30575258e55188b114a524660b581ec91fb3c7c5288f2091f3380c4608e048ba334742e848f58d9e20043f0450789e22a8c284850716c61a82123c4b9164e118a121c24704860aea474caa1114a25bc36a48cd99ce073c67448bb9536343c68d88e891472a8c1b684dc88a3115457284509133150433b48979da638cc287cec11c92143a43dc6e90dde094a43ac9ab1d891d5e4e984a30ead21c62c2832a90d30fa44ee48678536287c139486587d21d9242ec2cf03011ed60cd87b490ab1cc4267402784a221144c08905130e009a2dcca9d057600fc2dc4827859e209a41dc2250dcd209e27884548f6f0b3c1994765807e0cd2154c8eb0921013e0278540849f093c15489808eaf13c4167845485570a6c06e8804850f0a6c0cc8287018609e2103c16b040d094612882ab1301081e14682068e7f21144c082ab0a551cd647f8b5d11f91bf615c88bb0df905760b2815c8e670be43e08a9e8e1b150411744118df6104442a46fb981e037c60841239a06345c0914285849a0a144c046e58fee3792369c4f109ba2bec271468b92421682339c4a51075198e04781fe8c6f1ccc39a82b88c5b05a410044118822060c3318c3a8b672a844b585b28c47218c311462b894612622fcc1a10f6517764df8b53138116fe13f81cd064513d616982cf09e916ee02f8065065d16be02e802f065d15961e78a7a8a430aec16685208a9b18643db454387f634b46a0450f942e3ab227ac8991541058e0b1844c89df2a842e6845c87f723cc1fd442791e6109a267c8f30c551236479863688d723cc3b2438f91e60e3a230c8f30e7d0f8e47983e288bb2a8451785b6884718444ba89648827128c24d43f7953a129c2c1825c877f2a644be85830c750df65518a2f11521aba18ec30f05db12f42474299954622c42874229954629b445e86a6841705a4239845283db14140ff41af85322b5440e41238b5a34b2063c4ef0ded02de22e8eb88093243c0f28900801301240048aa9153500d676a8ea50f25002654f8009011e01241b88aa1002e004423b8035153a25ac6e18ab9197e3b7c26c8ce709a613444608e2b016e02e405d800114da233461d80c7115e060c3a882f5198e33cc1df8cf11a0e07b465682290d06309c3918d031a3a174421182ed103612dc1a7812301762a7c00080b7002e004423b83711c56230426c84d109a63b7c55c8cbf006a2a746e18049001207b46568229184e339c53688cd018e30ec0c1875105ea33cc66383bf19e2341c45787231a0634742e886830846) (q (ReplayFast.packedGroup 6 0x2f8630d8a99033e2a8a5efca9912fa160c31c447382d211cc2274bdd806e108a5edc5c3077d2f6634c8a82977f20043dc442189420a3c210493782d624da5decaa3098e2efa084c6cb0d92042458a487d91ca11421b4c36910f9223e10e82c888fb2c6c3a1447b914a223a04bc4490576025c50d40938126113208bc47d022e045423d8449177a0aea1ffc3ff0a221a02069c5b501a60d1258aca99162a14a25ebc09f0e692f562f28a0897a7166c3b8449f82da08021aac49f06aa15ca115ca9b038a143411b822a97a30f6c23b8b8a925f2c0c3ed43618a820d84559403b80760ada3f5c8a517691ac63f586b09083100c559435f914a262c4f441bb83762a720c8c4bd0322129c0d0849683231f743e6882114da2a8c5e88191114a278c49782ff05f22cf40cf890c81cb2c14420835f01ca090c42a419183221fca5e8c4bd0f85105e2888403082d2f3e42d86e093c70be417f89e30a292f3638986e2979728bc2d24bc982ae1b9a486ca99153a0efc2c189b70b92087437081b784ba06da01cc90d00712f1e2538498957f119455f82c88bb723642ed8332978b015c152815d13260274349429995461cdc536829897872a8c39b8bc1945e19ea541c54115060aea5dfca430bd905760e0815c977b021c05e4bbb856e178c0ae48c38fd2230a529c3490402023c1df497b97621b82358c97b0d611bc6312898b14a500e648484650b0200e224ac4950de21b82531c4050802156a529c03712d9244e551873714a51ac65318a2b0d6105be5568ab30516080a079c0f3015d057e0af816f12252ee638b8260976f11d47694bb5931618943474bb3953217342944bb1894e126238ec5a508ca1c7224ac4a709292ebe342816d08a51c963928382882b050420a4bad9dbe18c201cc0390dc12a0e0438a829757179c47d4ba983a2074c34942f790920bda5d2c169057527a64b5803712c112a668089e915d1031e25480c69747131c116419f81862e8a0bbc19f03a205dc35e4ab182762ac234cc23317490ac634c82b08197032c078834e974f12f40d18ba7091d2d565aa8ecc974f067c15b4ba582d20d225d1c1a1053e1e1233dc6a116c619ea5d0c13b14bd2e7e696848c96af3144627814f13fa2d5c0a94b9d953215fc32e86f4972710445c94b9b80fa0aea5ccc2910de92e5e5518a6d12c52e566fd86b897271c9c5854b918ff62a7a5c7c20f05d22a9236bc4f3039a161a08dc6d702352c5e54f8dd90cb22c5a36bc8310dad2ce64d58ead1d8a3b0442b8b3895b709fc0e58a7289df25f427744218a022b6a206c42108192c6670f8ec51c662c625c6c99f133a2652568c509145e138a0a9c15318a1172e2e58ad0885f39242174b8b818a288a5c4c8f71bc92e1e725842e970b016422c4b2f965e2a92412c1dd017d1b3e3678824970721842a54b3f8b922cfa56cc787059121066ec8a9f1b9e2a046f08dc30cb22c122dfc1990b7e2b64420442984fe2dfa20cc41908512e0634e89ba96ff287c34d4b7d85fa288a5bdc1830c692de66fd8a1c96ef38ac3a14b75813a1aea5b9c4f7011a080a0aacc5102aa313a4f5c33b13d52d466e18a80962b170c4fa4ae180a201b2394ccf91a021ca458a4a979c723932540c63314f2376439e49bd85ce2652052ced3014916ce4b585b30e3b2cc436d419382f6059c08d416183260582188ccd10e3a334a067c0cf06222a5a489c01715011dbe430815b12251c660e4871888d7004400789bc884b11ac212438f871e10923b3c46b0ecd15461c787668843154421044198aa2106235cc6b90edd2b1e35c8e24943b1ae471143df87be287217ac2f5143912366a3848c93db33744f64a3995c228e2548cb4d154505860e0816093b72b1c54c45798af22a62275c4eb1545271606f8a9090d321a454e428783b20a1a369c6d315450d0e0bf834292cf2a7c20280570b690fde25183f6831b18940c640c18802271200fc023003e276a018c0c100611536431854c8d2f1b0434b438782da0e1a1e1c05907851cc65a88a9a815302a44b3412382462a6a267c731099d2dc623d847d08912dbe076844891c72484471497f827a25fa5b6c09d056d2dae0e9808103fd2da604080be8c0b2a6431c83430c0923e647c8ece96cf01440a7813096cb13cc2c34b619c9a38ac71b4b5f88021efa5adc2d5057904b604e812c8ba702142e94b5995fe3b5a5abc47d08f60aea57fcaff1d992d564e58ece937f05244df46ab94921aaa5a9cd2d0e5d2d4668781228b5f16bc2dd85a0969f38ac71945d58706027c26a43fb8baa0fea048c09115312d36278843b09c5241e2328845120d2d260008b458c2a186415c4b41953e10d415d82d50699210613f81cd04e918262f08608901b13cc4204721901a1c8259fc90f0db52cee2d8872895a705ec56948058536076440247318e5a16b43984b399da61d26318860b0e912cd631880a494f337e453c4b199c922c6233ecc51029e313a052c02b0c16154433e8421014a1032570c45515c2113a599c50909e216da0a9cc4f02a305440a94b2f85d6083a58ecb1d099d18067668ecf0142120c2408600965b181c2304b29813e2962593c2a502592c8e2408454964318bc7624b1f8b0a18ea58ecaf90e612c6e6e28a9d153e376432c8ad6963310bc4d549c9939219820d6c1ad0c7523964ea88e4962f) (ReplayFast.packedGroup 6 0x2a7a084c03302120c3c54f425b92fa148a084c03304d609a406f825b0186035454f82f905fe1a4c54c897506021fec25383f7036e1fa42c185290f0e19e404781650f7a07b41648aa1043a1f74084467b8946210a1f5c3390f49099625184bd0935097619983eb04b9091e5d7824684bb0cbc2c285730de900ce06e8032831f131c5a54033911a063c3f2826b14962a7460180df01862a64294858312ea1df42e086df14921f7401941b7953a25d42c187e5136e14a43c385c1036e2184019825d100e1f7444741b7953a25d42c187e514921ec434686890dc200dc0db418f84d6292c54e8c03031e2a84134825b0a0a2fd40ff826501862a62132c7e90b0617ba0c7c26b04d2099406f825b01862a640c7840b0d6a2a74601888d0fd22ecc1df8583011e13cc0ff816d0cf61f7436f46b584d6292a33dca990fd2042429f865b8b061b7a304c2c116b5167632d890f0c11142e45488ad16c907be2858724831f030c13580df01ba1b0c5518a9912de22c45368c43153e1fa42478491180622342b881910cf6128c25f8a9d162a26dc2948583133e1a8c0f788db043a1ad42ce818e9887269c5258a9c95d712fc575417982ca05e2620c6c7091d2c8e1668b2285130a2413c4bdf953a128c0448938968f0bfc54f42ed85fe0bb236ecb470db91c260d0831c8bdf05b40b5853489b7294452184da831f0b2442d818f0e1111b623684528447088c35a858f0bdd2cde54c87d50fe2173459b8bde987f128c24c4bd1887a0f4c5e84c3d8a1214142798aa111622772365c127006e1b2a61cc7130b121c222f4c17302ce216c55486e1153216042f443ff8b161c4c22c429d853a12ec1ff4b8193aa2e0261bc6930f8130d65518a5109c2076454d4c338d26123a618c1c5069130be5518511154607642704c2d88ee39525b8cb7112411bde14486f698571a540018812923b023448e4c29858e173a18cc2cd06320e7a571c29b15c526c61e989b097a303745114b4b9486296c5a586a696ef285c5bb8e4a8f5f0c3c5df46cb8d961eba5e7c66b11f129263d886de8a4f29442938a9a83470c4c0d14901914a26245248900977f0db45f341b1854a015c0d84baf8b0a118a0eec2211381076e0ed81dd0d252d965b28aa28477093411d83d49747183c2e4897d0cb62bc62c187e90c8921c654e82ff10e11926414864887bf0f7c66882f5065232b45788cd28bb70bfc2ed42d585aa2a7a436c86d106221bc5e74b698d922eba1d2c1290749204617e8bd082372a844be811a8e3b1c745504429837e10a2123c24715311cc60e288108837106c398479588361e52072c0e5153d05660ac8ba28d7729b446441d383a61aea2dac7e50b690d5617f835493c70c3c4f1415f8c1e2efa007c00f02bd2cfe59f8aa08b97172c55044ef89de2a82355c9e70d55064e0be819295ab229c56a493f83b605e2170caa305c2136a2cfc59f1545020e1b9808288b71b3422d46b193b21ac20e1c1c316d11dbe455893e825704ac3b74813902638fa52dca5b154506ae35481ab0e1116ce2d98aa098470b24610c845130112be0b584af07692bae2478aeb0931306e2a587d88c9323ec39f85e70c92191c60d4c1f89460e1260ec4a30931306e407885b08b119864f289e70cc1306625182a88cf719ec5514c07980e2a8260bc8a10591305628d85e498270bac34a4c118596177a607c8eb091d277633d8aa2920b290c4824303953a128c24c82a9058a27741814c0d85221fa413943a38a0a0b1c1d14c0b810a070c0ff491982d614145468918902739041dc881298132a8416787a0980f0b0c1d048df8d12237a602c46d0a611e5e09d8796916b0c3c45a41d5853607541364825858e113a102c1c515660812386c70d1535077e0ef8a1f103d1e9e25187a68f6f0af415b4083810620921acca9d09461eda18ac16702e20c541ac4c03894e1242600c68316152ffe363849097fb1a4c1ba4a7f850213dc0e68a7e923b073427b80ae922b245448e8aae957b1fc455e4bfb897e18aa5fcc6230b320ae244fca9912ea227a5fbca9f096e0b641a24327883a1d4c1938bb78cae385a22dc74b08b503fe54c803f027a03fa3cac73115d1089e57b82270f2a2edc3054bf5811e0234294498f83222a7a09bc98f026d2fce7258a168b6b0a4431f81fe85ab0d3c2da805100aa0aec16a82b68ab713342ad4bf1859e04625f7c78710b50d6e1ad8ab297db023c0574925917a249201dc6930075058e2528162966b1fe440183828d9f12fc25b86a313710e9635186ce874705ac2e742279d723abc76080351db22cd2053caa1074a0e8a03bc6a9044d01be0378a59014e01dc1d1406f80de01d41d14beb953217344b784b88e6310443a88cc716161cc25f4c6c310bd2f9e1eb8b8a97cb2a8c27985868da31b442474be38d3e2a6a47cc8f91d992c9e04e8b2697c3020449b4bc9987622bc481499b953225f4030434d953217245ef4347953e0d1c587834c838f155c361899b02ae071a4cdc6c30aae2f22493c2f910362a7a35dc00d0876021435d48dd9546290c1144729924e2a722d8c281037e23722c9ccf91536343c2d6841c87f710443a88cc7161618d42d8872919f2164c1fd899b0e5d22d625288b4978b23ac34f41918f8206445e288a514252f163e0830f17c2189445889e3080a186c54c8bc51535))) (q (q (ReplayFast.packedGroup 6 0x1d4c318874300561d0420c873d15ee24543058c5d03723b4a110c0f911de04dc03b8c0e83730ba457f41638c4e18a42638a6d148626542a5859901d6055e0e28698826f189c31484c7117a29b41698a9f148600040048891132a152c4c083a50fb203ac110816d11a2113c55083a9090600a208bca9f068a015409b40f9880a189c31484c7117a29b41698a9f00ee290c06f80f900ee00044758be281f326542a582e70fb203ac349811710920e943518a9b02da25fc22785991862150424080f90289045e54f82e70d2622f447f86cf091e027c54f82e70d260b4c47580091122055c54f86cf14da03ac2028191144e28ac1d286a30d9a26040b689b9055a0894227849309061fe45c2811682af2a841d286a30d9a05b428c8a7e828b2a2c2de4135891602ac226411982c600ea08bc13516de0d12081c987131200f43138629098e2a7c03b84a3110a0bfc44181030002211c0958aa109e2209c42e816d187e292c4c687b513a2272c0ab85348207189c31484c714da0b4c52189950a9603ac0c0816d08b500f63138629098e22f453682d3153e01dc52180df153a128c17f857306ae0d4401e8405037203ac0a28181023205b422481030002211c47f809f026a015419e82b70156126a081c45b132900f60818a9f153a0b4c17f84a30ae60d5c45e8077099a24c4195803d047a0b4c54e84a3119e2a842788116847b24144248847132a0b9c09b4103953e2a7416982ff094615cc1a88357117a18a430d862714da290c06f82a7028a073c39b854b153608f4279854117b21a6428a8c3103ea194462683db02ca134c081840e854f290c45e88a1153a189c31484c714da0b4c48284d5108e152c07583d5023220f415d851d05d20f320dcc1cf0e6e152c54d800109e615045ec8699186219440b288e70b41051654e84a3098e0b4c3ec80eb11a22a841f48116826f0adc00487b6822f2a8454e8119104e2f7c0dc839e820b2a8427882910fca18fc3cb8319074203f426c8a7081e704c4202813681d714243568a25154102fe22480eb01e5020654e82cf10d101de5f08aa10c4a22a45368a4305ca18a4263894d153600540068b03010202fc268807701be04142028a9f16d60b94263897f002a00345818081017e134434c809d02b22b541698a9d0946051406382ff06aa11541f28573022e0d440b782a7012d051654e897f0946031c17f84550bbe15cc08b8ba1028a0a9c46c4b6b932a116c0b6828116d5041600a800d17c22a844548a6d14860b9431484c7129a2c0c0408a9b017e134434c807706f214544b8896b18ca2a7c54e8629098e1d2c08284a30d46116c2dc816d03ad31964ca884702b2233c4824b2780ae2c9a03bca9f153600540068b03010202fc269809d18ca0a6c03b4c6594862f843148a9b05ca319400a800d154222a453682e5098e25345818081017e134422d816d05022daa632c03704960f0454e424b85f2265401b824b153a12fc61f4be181062a6a5b4c015001a2c0c5f040b381660d22113cea51d5a215c318802b044e103241fc2f905fe1a4c54e82e715aa0ae20ebcb6901eb03d422640e1838a20fa04cc191154101fe03f809906de075c0704c63804600641408541010e06fc33b4c6181860a6c5584c5f954610ec3f648a7818625fa297c8a70a5d05660ad854502b1317642d86c30fca217c16485810a3e316e370816d094e113235fc4a709461afa104c1690a82082262cc7d7134d315e061889483db2a642c1878680cb02340f6405d80ba01942d048c7918e2a8a62ac0df0c3609b2629c4f709c9041630d80df020929e653c8dd90e7931361ed8b8a989700045d3477d8efa2a82604caa107d230221bac1a706e9312615c800111d5213e162884e805300a400181b88dbb1b74371426585fe06841324b639532171c29440919532186c048429995460a645b18b9691871d2c40088c2913b22742ec4c4785221f941394c4581aa174a621ca5114860b82340c40101ba0db41e54187830e061422c423984722a6a28bc29b096e100c28b8680983f376454f876b0eda2b743fb477d87d21df21aec35d06b51e6e3a6879a982732fc3418b1497df22ec5884baf9532186c5244bab97de1b825b2c01900462a125aec54b02bd26464c8872a8dfb211c37e4b5b9826204a391cc3b153222bc391426b84d638fa5a5c4f309c11dae3b58dd91bc920e641c8bbe8c6b104431a44338db60b4c21949ef914a27ba589c9fd0cfa2c4c3034b15998e2c2a15ec30505792aee2828698950f1c3c22c41a982da06a42044a25948622a45124a49950e2a624f9cc1f153919ee17f867a936b1c4c2d4495d9a3634c24acca6d1369245667c85ad0be5236e1f48aa1099a22c44af48bf94da25621d8c8a507622a82456cb4b15451c966ec88f71bca1dac462859b143a38dc3bb83670f12393422189ab1d8a3b5c318802b08322bdc3058ed31d823ab450b8e490e4a38ca1d8c8bd11821fb2003ce3f1c820ec40038914911f2aec54d488d896e0c3c24748438cae20ca3dec8bf17550afe15f8b5a8f6301cc05189f28b3b17242ce477d9542023427b8c068e5f2a7c6ec820f0ed91cb6551874b11b91c966e685228dbf25745ae895a8d6b1cb42d6872e8a472c5c70f426b922a3902134c35106ae2a12085c169021504260b681ec8067042454e803305fe) (ReplayFast.packedGroup 6 0x4aa1a2cdfd14390cae6fe8ac6864337f435c431f91ee1daa18cc8f71bcd0c263fb876a860f34bc24642f59a5e2ba2168c3df1a090b061ef8d0680170f7c00542af85ea3412156c2f51a0d0a9e17a800a852f0c1c395425b860e340a125c4110e4d090620887508307060c393423d894e12fc24c42218bb62a720dbc1b71531086e20d86b483b729b4378403d863e00f20ebc6c91185063e0c78aa283a71b0c3fc87e30fc1074617e8c4c838300845b241bb96962a8a0dcc25b153905e60e08178833b0f6c46d4163948630d20adc1290d95035e4558aaa8103035c040401b81b20c240d3801a82b3227454c414593161ef2007c19d001d04de2c08887110a1c7209ac4470b49048e3ad812282572c441c7412397de0e3a08cc1830ea1045e550843d1811043654d8d0f0b5a2572081c10306520bd454d8d0f021a16b43b38d311a36341c6098a9f0342265a088c2cb0ae504366878a9b001616b43b1410585ea002c683875a82072a7c3fd8cac81f31424279859e81e32b4c55f40eb80ba0aea064c9750c361b7a040c36f0ba501de00981d2809f160c51c4049831223f201dc03b0c362a6201ec4350642024a01dc62500ee2a7c01d803d1486013c3138629117a131c0248aa101020ae42a583a502da166453f4081908e08b44a088288093290c54f803b00ee00f402780df1536189c31484c705d2243c52684f3038a1a640788a4300ee00ec54f803d1536013c3138629098e293427982e9038a1a640648049121e22f404082cd01d6250441482411092211c3a583a50d4605b40eb844f026e0fca078c8bd057625fc20284d5013e2b8a075c4c7153e08b428a82b90a96101417383a50d4605b4227848101da2a2c08b40c9899a25ac54e85b909463042024c0df148601dc01d8a9f007a2a6c02786270c52131c52684f3038a1a644878191117a0ba40f986db140a28ac51381e5009223fc4808405130e2504424884712fe155c36182b905760e94351816d086e075c3fc86bf09260da415781448103252449e8bbf1542243c03dc0490db5013e0278a9b153e01dc2b88731001223aa027c07b0d8618a431384c7117a29b454d803b153e01dc521804f09461284253849d153a24940ad82e70e960e9435185990562058c075816d1862020411a86a30d862a7c06f88e5089e032442289a910b60b2400185810a821b8416087c5174e1c2a064ca9f0d9e032c15d8003020625fa040ca8b130204344248051158a0d3c2a080f1022d013e75c8c3b03061d4417a88af0c36309c0648c011a0e22ec005875b1a1e01ec65683070246123421286c30d0618a431384c7117a29b454d803b153e01dc7158a43020a04440ad8001108e08b4492804f130225544a0893504962a7465f8edf0436395448288fb0aaa1ad41e680030e2617c420380810e6e1f1c50283c50b6e1ca41c383248103371454e84c70fb203ac75280f901560adc0408aa11c2a195c4888725106e2bfa088c4c70572152c1d286a30b3203ac0b68c3108a608d44728a8b093104161808a9e820710142aa40f987ea114c618823511c901ee3148627117a29b454d8a9f00ee290c2528aeb00f603e43da830081f3129426380010572152c1d286a30fb203ac0b689c11852173c2298aa10582239451780190a8230c2027c629132a1bf417c8c4b132900f631482f90d2605644de403b948622f407c803d0c4e18a42638a6d05a62a7c03b80df02061a4c0dc8103148622f445086270c52131c30d8a9f00ee037c088804f0002211c430812b007620a4550885b10721b0c28a887f0209013e54f80770d26189c31484c7117a29b41698a4301be26542a583a50d461f64075816d1516234454d844f089a12044ea84831542122401483a90b3210ec0278c308223040c3138629098e186c53680771486037c0dd815b0e960e94075816d153e1a4c3688a6d0d5622f445082d3089e113408884a1094a129c09a8aa10232216c38a87111052247c2a983a915360bcc618810d00aa10ea0ddc077153e040c34986d1148622f445086270c52131c30d80df132a00dc0008847025600ec4148aa110b620e45d881050a2906e648284d51092211c04f89950a960e94075816d089e113408884a1026e045c619840316e2098c50d413789121a7c54d410d90922a7c17b8345021a210209ac2d111a2306a08cc8bd11aa20e40828515039a21bc2da86e0820b0b4c2668881020a1b82081ca43117a22843138629098e0b4c54f807705ce005c4ca8037108e04ac4148aa109e20464361885b03a224ac0b284a70b6a1b8444087af0a2903e63138629098e0b4c54f80771486037c20289311282040c07c825f026e20fc3498b0f061a2a842788119153625fc0ed81350d862a6c27888ef092e129c0b2844f127e16d44c081bb0f3a275414b413781f223bc54f8077026e2e9c07c88ef026e2a7c06f8405153625fc12f81031b86252472a803d1876060c3a882f5001622bc30d8c2701923004683875b0c4e18a42638a6d05a6376403b8e2b148632fc3918d030ba21d9c11084bf0d9e12dc4c689951d7226e40958ea50d3a2a8470b8d0f09e2048c08c848d195a307c3fb86830b36379435a8edf118a373450e8de11c6e1ddc1b381b905a6120c0b4844e8373204c5c78e4d160a110c70f89ab1c663b14724878f142e3ab411388571d82)) (q (ReplayFast.packedGroup 6 0x25361518c0c92831e3c56b48d58cfa22745ad46f18e860d9c50c87530f1a00d675680350de10c8e13f832280573a9475688d510ae18c437d802b083124fe42d8386847321cc2f742279d4a2fcc75688d5044e1d4c5ad82390cfa0c9a49dce2b0eea38cc46688e692630904609486586ae219246cc6fb083107be30c89ee83631e340f787911d9a3b3c20c848303621bea44bc77314320d9c756878d1d823b6446c46f789da1bda052c8751dae18c43b98a1906ce3ab43178ec10149205e76b8e1f112e0fe20d9c1b3049519063b8881687f3190449843d187f20f4249acead1dae3b0453b8931916624d248fce3314321eaa47ec8690831205e1b3836f0f12208c40b48cf875a0ecc55648218e8614f23d5cea5126101d603a8191153d1e6675288ce807300e44eb83828cf3031433c45a79c3e169c7668ecf09061dd41b38e33119a110c43a878d0b4e2314767840d13aa21a40d8cc2b11f905d63a2893a80eb01d448f88bd14da068454f84bd02ea208454f4175976a1e6454e4089963207ba03ac91f0e6e22f45368aa102ea141c54f8a9d05fe128c088805715420b3c1f4809312721124044803300e905d648f87e515422a7c54d803302ea22f453682e501062c9c0c78629018105d60d084bd0d861fec61b87ab02ea05b45dc81b0927b1dcc54b88e692771dd43a1841f170e236a48fc19f1545233e46788570c6221a4015840c836706cc58a49019d4a38cc4668443120221d4756878d143223147208419123e24b643482171259236646288d8926b21a420c4755861a224a2d3c7751c660d9c466875480eb0e7c03a85a68eab1e24221875492633ab4480471f8ee2208c1b3871e91b324c420c41ef8f1a236201cc0390d1a07bc13047939d5a18bc46788570f221e4a40bc8c50886205c20c49318c6221a240bc81710d124be2218b3892371bec20c49019d4a233c42b863110d21064015c02b11ff1e3446884751d7123f650c86311d5a215a47bcead119d23be41188e786ce110c46dc78910ea23663c88ed70f27106431886fa8a7b392429e478b8f263b52317c62f0f1523563178ec691a326ac3c548cf93563b1a466ce391c9d1dd671b87748eb738dc72742a7854e1d6a005c00b0eb51e4678587908e9f3c2c3a746fb9e161bea462cf0d0f2122ce786874e90d33c3437d46fd94da2a8a2e9c93b0ba5082637e82b8803b007410447bd925e2a8a246c48d154501ae0358a9a8ea3060c3a8436190d22a8202fc05f15350d761ae836087bf22cc1ef415b8c52056a1b7c7bd153d096e125825a80f30dbc03c48c3839a2f92244c987091122fe2cd87729157221c582406b813a01ac220466d8c4a037c558457f910e2d6a048ca9912de024227fcbcf0cce19b20acca990afe056225ac49d096a125a1f6c4a109fe0fb437b467f85a6113a195c67f06552276628866f189d056633781588473349411c8d2291230094011820e910f059c0b886be82fb05f40bf86be910b006400e820e9103370c5a88633065521fe15f82ba8e3f110c786871e90df143427248698b8a22ac1f34841905e184a41fc4770e610df65518a4306f920f653c8e1e8313062416444d1998e1342356c9d70dc10cc668786ad15350bf654e82fd06ae0cc241ccafd074920de1b684f114650ac626382b08fef2c141954723954222a439147c785f203223e2c4a706011ef65c483448f5f373423147518d062bf2356cafd0ea1154e57e8b3a8317154c2d1418983160622305c2eb041d118e18c86ac8313062423143a195ee3b7c30540ad95420b3c27883a080c700cc69c405f83b202b202dc05b00c61682017c02f00be16823cbc36d07a62df2075c07101d51e3e54d8d0f0b5a2c723bbc82f12491dae2798bd88ec708f410e466d8cd6028433688f8868b2de445c8344895316b4254475993ca1c2a3a8cd170e8316b42a1473d962e2d42395cdcf1bb220b46f08e1f065638e43bb841f0cae3932290c5a11535082e10585208e4f0ffc55f4195832a1fca391cbcb15411c3601d89dc8903016424046dd90b60b242c086dc89a7134c55046f190ae1d22368c7e517d11b366e786328d972a6c51d870c8d930c3c25b84988d7f2a9454e8659153d083e1078a9e8d7319fc190433187b60cc235ac68316f62be2316c2330c591ab61a2867f9bb2378233cc40112fd194631288be8c7f2a7425183590d6e133458f45a9953a128c2d445f1960a2d4c26f4111953a0d4408845df897e126229dc19904fe09e2280c5010a7516a654e835105960cba0daca990592216c2be81b50cde16a22edca9d0b06188c0dc45d392ae254c48645cf90021b0c56141b9953a00dc0dc82b88b7b25d421645b7896e0bfc60e45b582da13c442e451d93762e04466424b84962c2c4f68a950c690cc601f83308a332cec2a182f509b316b41ea44d387ae1e82268cb0b0366060a246c545115912264b489648903015c381445b837a00da223c0370191106e019827886cb10ec1fa436186b60d942a0435b86b60d82208c67f10b5101e232873487eb144c0e28c5287e718d457c43e586ee23ac55a43df8c2a2a221eacd0d15f10f3654e858312ea19e21e2c453160e113a1d4c8270126246a1d2ca9b1a1e16b468b8b9e8307060c58589ed152a2dea1c7c11918250d5665686831725048e3ac812282570a9c156875b1176) (ReplayFast.packedGroup 6 0x181c42d869d043a1b9c11e81dc805f2a7c5508e2b0cae385467c8c251262340412082af11762a640ba83a5054e109454d85ad1a1e345c01981cd053614ec1f98b53063e166c3b88cad007622a45368a1312de13cc61d8a431d721a0c7528cbf153a37142518bfb0f5e208c20f88531c3e38cc21788750f1a016c48a8b1b0e8614f47568ec1028e2a742518033039a2a6c54c8aa11152298c01d87e909e60a740178ed71da63b7c3a441479caa3b7c37840418292297a00dc4a3053611441e282cb058a05940b482bb00362db4020406d95360a6c01981cd09e6026c52f81470456028c12c8a4f0825016e6288c4f13fa19f40a1805b08a20f141658ba480b727f42ee88e51842181a017ca9d1d9a3b3c23c847f09060bc410b84350f3a1724028802f00b60cb403642f18536297c0a38a45014505d670a8c25048233e4157893111760a9c1788dc30ece1a0c65f8407153e30ec54e87fb195a18d46808b3b060e0c242cd8edf1542195c75c8a9b1a1e16b41f98b531b9a1ebc3b9831b1a7219ac7528e15184a090467c82af126222ec15382f11b861d9c3418cbf080e2a7c61d8a9d0ff632b431a8d0116760c1c184859b1542195c54d85ad1a1e0fcc5a987af0ee6373418d8d390f1e2a0470f8a97053606fc76f8a990b0625f475c80dd159a30343638901098e18642ba87871bb202840be8e2b02e919ae72a81968c7b1854263431b85363b7c4cf899d1532160c550897d1152195c75c8e151d4a1b0c3f48a631336184c4208e2b098e376431e882302b615d46f0841f00b202844df88db165e0c6a0beccf9184a2a6456b824302fa0bac53a8b2c8a03373407244079d4a3854612824119f20abc49888bb054e0bc46e187671a020e94184859b1542195c54d85ad1a1e345c54f87fb07e62d4c3d787731b9a30ec76f866b1a7221545a88e1f152e107c6568eb90d0632fc6ec8e2b1c6610bc46d802b1d9a3b3c29e848304861d0a0cbcc25048233e4157893111762c446ec86e5054e1d9c184859b153e340465f8a9b1a1e16b468b8543032e373420380e51c3d101e7528773152e107c6128a99088624f443a8ecd1d9e274c24189d5171e181c48181b085e32a7c55086571d721a0c70a8ea519f230944988d0104820abc45d82a7197e2a6c68783a50b5a345c21287fb1dbe32b41f98b53063e166c3958e1519f230944988d0104820abc45d83a5054e109454d85ad1a1e345c54f8a6f0ff60fcc5a9831f0b36128c17f8499096612ec25f8cad1dbe1244025899f05362a8454c896f1876290c45486571d721a0c7528cbf00661fa430d8a6d14c6096471587711bb20dbc411841f147639541788a9912de3b3476789a5134627544de860114e2101a178c8db085e38cc70f8853105a1ac448089b7122a19c462782f10a020542395cd3910aa373c18c84630e5529c604f804094df30941208cf9055e24c445d82a71a020e942128d0f1a2e2a6c2d68c3b1542195c75c86831c2a3a9454f8cbf1dbe1fec65683f316a60c7c2cd866b1a7221546e7831908c61cae416872b1c3e2a5c6ec8d39153616b4687865918763a946128a9914de38ac7194a6f885e00ac46d853d1d9a3b3c4e989d50c0e29bc7158742940b19f430380050d9519ae70a8cf9184a24c46808241055e22ec1d282a7084a2a6c2d68d0f1a2e0fcc5a9831f0b3632b45218aa11152195c75c86831d4a32fc54c86c30fd2186c53682290b3e1cb43a68e2b0d4a28ac3b88dd906de208c20f86711c3e38cc217802b11b614f47668ecf16aa1d0c4e989d50c0e17cc58d803712da26dc33584928ce32a6c2d68cf9184a24c46808d0f1a2e0fcc5a98cad0d0632fc54c8853105a00dc4b689b7122a26246278671140928ee6878a9b1d7238545508ea5184a2a644e588e71c3e3b34767882d13a627543038914940b160c01b896d130e155a420ca990fd22a8459f884103d926f654c87e90d8615f461c8061098d1b0654e85830d8a1b02480ca990c2a2f6a419c56906f6159a072cdd91bc2039237cc30f0946126425984bb01ba1ab44de85648d5b0c3c25183cf149e12622abc5570d5a2aba127c845049e1be2406c1bf05360782352ca270d491e5e1008677052217ba214ceb91c7e0ee432b883312010d1606e8796848733e456b8891110a083c1218a04832f2de41a28891110a090c2a141618e6206fc13f8161085220340338196943b38cc30543f3997e0fca50bc21d0235182e46684431d4a3ae449d8ecd10ea17740d840e599f2309454c8b0501ca05f44c8860713fa182a502c9fd07c527be7528a191d5a215c76087490f161d4c34183e30e8524b630383e292533a945508e1506de387c3ba8e3306ce233422187ab10ea28643c68e3f1c820ee44628929125a1062477cb7911dd22de5ca86b90cb222da4a0c6830be513661978585175d0c1e5cf84d9060d0fce656868307e5240e48189410e891ee630d8a6d0f7117c62f88e1e93db170c31040e3834e038c2b64179834a05e24e5c7751d4a38cc46689ab11ce38fc72083b9160126f614a82729357110c75287731432107c01549978d2e0ae2378ceb91d4a38ac32b87750de126365f9802a8237119408d47939d4a38ac32b8771104638cc1b3844314321e4a360c6c1037125a60858a8492bb0dc41b988ea8417141431a8903195a27f433e84a50415))))) (q (q (q (ReplayFast.packedGroup 6 0xae54c801b005e290c55088a9153606fc0158623098e179c2e1879b01ba0222015ce1519f2309412082af126222ec3418cbf1532006c54f802f0ff632b431a8d0116760c1c1538425153616b468783f316a60c7c2cd81bf061e26744cf85f514862a844548657153a371425187af1b9a012c24c8773097e25bc4c587ad00561e3c69c80631002051c1dd8a7c80573b7c752873d1c3e2a5c20f8e2b1c6610bc015847d0a7900be54c801b154222a432b8e1519f230944988d0104820abc45d82a71536343c1d285ad037e345c212802f00c6037c2a1831f0b36077427981ff01ba00ba0ffce550856139c4b7898b13fe284403689ed1b9e118c102886113d2203c35186850d2e05b408d89db03fe1ffa102cedf1d7238545508ea50e7a38ac70f88231c66110c43a8b1b0de107fe148866283bb385467c8c251262340412082af11760e941538425153616b46878d17005e018c2a1831f0b362a8475c81dd01ba00ba0eece551dbe01b46e78463105a387c71589ca82eb37143d78dcd0e7a387c54b89ab16361d12036ca9b0b5a343c54f8cf9184a21543fd83f2805f2a6400d8a9b037e2a84454802f00da0774036801b153606fc5218aa111522a7c39f81750111077621584e7131618444ff8a1110c227b44f4880f0d2e051c08d4175861e2a642c186c30fd220045d1885b15861fec11e86e080db2a7c54e82ff09462ffc54c801b17f62a6c0df8a43154222a439f861115a6051c5618ac9157d00be612824119f20abc49888bb054e34041d284251a1e345c54c801b153606fc2d68a43154222a432b8eb91c2a3a94017897d00da34e4191854307e60c7c2cd817515362a844548a43003600bc03681bf011105d642a8e551b9e184476f882d08c61eb470f893d0142276c0a386c704ed051e54c89db129a0ffa044ca9912fa18443d6898b05362b3460686c7136e276c327864d0c961164387890710b501b654c897d0d861ac44008ba30b3e15ac39f8ac3144e1982017cc25048233e4157893111760a9c68083a5084a343c68b8a9900362a6c0df85ad1542195c75c8e151d4a2a7c54e8dc50cb20c242cd806d00362a8454c896f0c221eb470a8c25048233e4157893111760a9c68083a5084a3714184859b1a1e345c54d81bf0b5a195c14d8a8f181a0fcc4ed8b5301421ebc3b98edf005d01b672a842b12de18445368a6714c23b7c3d68d390646150c1f987af1b9a21543198b051c3e24f4050821709fe276c11a8a0905222bca017ceb91c2a3a94715882310a6107c044401b984a090467c82af126222ec1538683197e2a7c01787fb195a18d46808b3b060e10940ba8a151402267c5068aa11152195c75c8e151d4a2a6454d8d0f0b5a0fcc5a9831f0b36006c03180df01ba29043c78e551b9e20b42318e1f152e110c43a806d0caa170c1ef88f111d101b676f8e1515422c6c3a286f080372a6c14d802f133e05d450681cd15422a7c54c8c0d0036051c480806c828f05d40178a0115322a844548a9f003625bc0c98e551c2a33e46128241055e24c445d8683197e1fec65686351a022cec18382a7084a2a6c2d68d0f07e62d4c18f859b1dbe195c75c8ea5153a371417f8bfb0f3e30fc3d78dcd034a069c58b8e2b0e4a387c4118ecf014238cc22189a5113a21d44de814680db08fc263401b839a2a6454d829b181a1fec50084f3154222a4187840103ba1b1c0d281a708ee103c1e5804d0036240426386190aea153408d80590e1e1efc130821302da294a00dca9b053a100418781cd09e62a742518c3f07b20f3c37c86ad09662acc0368675040a19dc00d8445011e13620eeca01154222a43cf8ab518062a743618aa90b06285a017c02f1535038e17f8bfb183226e400482c505b500be7528eb91542195c67c8c25126234040178d390d0632fc0ba85bf195a18d428c8241055e22ec5888e150f1e373c23181dd16a2387c54b80e31caa110c43a8dc31a1e3b7c091831f0b3630ec54f8e2b1c6637640be86f081c73a9470a8c25048233e41578931117600bc69c8b11024634043418cbf02ea16fc65686350a320c7c2cd8aa10cae1e3c6e784630ee607745a88e1f152e107c6e18d0f1dbe0a6c2d681cd18763ae454f80dd053a175c071847704e638ac026827b050638cc1b1842f1bb221d456b878d0e8614f47568ec110ae1d24769878b1d9a11e45ab842683bb33e461289311a0200bc69c8683197e05d42df8cad0c6a146412082af11762c4470a878f1b9e118c6878edf0b5a048c18f859b09e630ec5218aa10cae3ae47528a9f1532196417f84a317f6292c61f805b034e06941cd8e2b160a208c70f8e33085e21d40a380dd1caa376423086f0828f12cc25d82ff053616b42df8cad1a72073461d8e15154209cc13d8dd908c21bc472a840108ee0f2c0268564805f2a8454c817512de07342798c3b148622a432b8eb90d0638547528a9f19f230944988d0104820abc45d82a7197e1b0c01987e9007629b45318e2b1536343c1d28a130b5a0a6c68b84250a7632b41f98b53063e166c3b8802f0b060efc4db81ed011e3b7c6ec862d06de208c20f8147039a0a6c29d84f317f6292c12c867703fe08d40b6801b0bfe17744728c22828f370c6e68de100822cbc10b8b050f12387c719842f10ea3b5c3a48ed31d823ab429e874315ae17cc33e82bb000a) (q (ReplayFast.packedGroup 6 0x5d40df8a9f061e141454c8001058e0dac15f82db024a0a6c60641258762290c54c89750b0606fc54f8125136e18ec047862d08020a6c0ca898b0c9623ea0bac175035706fc04088eb159906560208b67057504965218583061e186430a8949101e131c15c88fb120a288c4c085590d9e04945d885e882eb2a644ba8583037e0c3c282861b00661b0c3f48bf5136e07b431683b10356290c0198001058e0dac15f82db02ea29b431181d7032905d6200829b02e906ae0af840101020a6c4758175180600140cdc21d15520b220afca6d0c46262c2118b8302bd06560a282b882eb010415d8051029e14820b0c32b005d01fe1878505153a128c1e989171272059403f879f034e10f418141479d723a9419587750e3e0d9c21440738142085c2ff8235093d01a6551850505fe21745258165034e2d32030c7f3032a066c3de402f8eea239c49d88431045006e00d802f0ac22a6a017cea5003638ac55086571c2a30941208cf9055e24c445d8a9f154600bc27981cd0b0e142c0b180611a722c440918d010d0632fc3fd8cad0c6a146418f859b00d2370c3d788231b9a3b7c75c8a9b00da2d4470f8e33085e21d444b81511ca901a670a8c25048233e4157893111762a7c550801b154600bc27981cd0b0e142c0b180611a722c440918d010d0632fc3fd8cad0c6a146418f859b1dbe195c7158eb91d4a2a6417f84a317f6292c5ff81a5034e051c23b82a31656395454d806d0bfa18444c58ad31b9e29f423180030e26276c38f8aff03560a4411a8073045d018654c86c30c1e20043f483ff0ff6051c54e897d0b062e8c0308abf0e1e15641de806906bd051e1ff82ff17f60eec5698abe805f006c0178561153501a6187837906ee303a017ca9b053616b4612824119f20abc49888bb054e01a46e187671542006c32b8aa309e607342c38e2b1d721a0c61d8e151d4a340465f8d0f074a345c184859b0ee200bc70a8c25048233e4157893111760a9c6e187671a020e94184859b1a1e345c2d68a9d15422a644b7801b1546073428584f302c6195c2c38e2b1d4a2a7c36187e90066186c29d81ed1dbe0fcc5a98dcd0f5e051c72a871f1bb202846f088ab125100be69c85bf02a2150c6568e551b9a1ebc1b38823088621d43c6802e828f2a7454c896f03da160c187837906ee23ac29f821d155224344a18a7c80d32a6c00d8aa309e607342c3814702a2395470a8c25048233e41578931117634e458881231a021a0c65f85bf195a18d428c831f0b362a8432b8e2b1d723a943c78dcf08c6208c22188751dbe225c0348e3282a30de41f241479a1e30941208cf9055e24c445d82a70d0632fc14d801b1546073454f80330a7632b431a8d0116760c1c2128a990c361fa42d682ff154225bc32b84f30b0e38ac75c8e151d4a0fcc5a9831f0b36054429481ed011e3b7c52581a5034e096423b86771caa08d46ec814682a338ac32b8aa309e60bfc0e685871d4a37146e687af10463b7c52581a5034e11dc72a844310ea225c2918e32828f085c32040898ad2163c4dd402f9b86309431a8eb91d4a33e4687878f16a200bc70f8885110e38cc3008a19126901a639e8e1e805f3ae47528633005e3ae47528c25153218cc5828e1f1c6628647568ec110ae0fe4769878b1d9e1d4c4ea89d3125a1d0a017cb051d9a205a015c7b50fe5006e54d8a99005e184454f8aa1003600ac1e08a9d12fa073445484b70e620224004842d08560be450689ff14222f1c6078c4113da176c0348697028e046a044c30f02f20dd441f402f8056006c54f8aa1153222a427984b71536071439885130012223c0b08517053605e450f83c1153a00bc1878379181d00be04482f906261a4c035809d0462286c52a8273050607c4017848b03a9022654c858315360a6c0e28731001205e450f8c0d0a2e2a8445484b7181e2ec4620849900d60274554821d0dc2128424e82371436046c38a871102a227e45138a2b069a124c53e402f88da114c0a6847080572a6454f8aa1003600ac01785b71b862a6c2d68cf9184a24c46808d0f1a2e1fec1f98b531b9a090415788bb074a38543d782a7084a0c242cd8cbf195a18d454e85831dbe395423a86830f26387c5a8878f133e34e43f4861b133629b4016402b953e0c3c00d84b701122a745d88a990b062a6c01781bf116a2a84454829b01ba303429a8215188208743708aa902361c543888a27145627ec480802a81132a7c1e0801a805f309465f8cf9153e3854341801b1262340412082af11760e9454d85ad005e395454c8aa101120f0415384251b860c242cd8edf0ff632b468783f31a2e2d4c6e687af0c6a25bc45884750f26387c5a8878f1a72316446e4089953e006c1e08a9c805f2a7c1878a9b003612dc5508a99115222d40df80dd05363034521802f0b062ec448085350b6e31042e986e10d4a17b452d87150e220844515802a805f2a7c00d83c1153900ae249803703de06e200dc6831c2a2a8454f8cf9184a24c46808241055e22ec1538cbf1532195c454801b005e26744cf87fb1dbe32b431a8b3b060e1094044802f00362a7c187802b039a28545008a0d153226744cf85f514862a84454896f131611ec4f6803701ba131c4078a9d028e16345fd85fd1595022672a842b12de262c5368a0d141634e44f6851905660c7c2cd81750f1d) (ReplayFast.packedGroup 6 0x2a6454f801b00fe1a0c6808cbf037e0a6c29d8cad0c6a2cec18382a7084a16b468783f316a60c7c0718edf005e303445e8e2b1876395475c85051d4a23ac622808506e6039417c82ff14aa370c6ec8d391b9a2e24036850102fa1ae409288811c423b3476780731c6627540b388cd0d2a26aa072ca9f053600bc475809d14362a6400d807f01c6160c0df8c0d0a7614140a18215005e23ac00d8c4506e633e46128241055e24c445d8a99153e01fc3418d01197e06fc14d853b195a18d459d8307054e10942d68d0f07e62d4c18f80e31dbe160c6068e2b1876395475c85050e261c3c34a80e51532006c03f87130e1e1a546228373013a0b940718edf117a0a6c61d8683037e395475c86a30dd6297401b854d14aa082415c8d3904e620bc0f88e17122e370c0cb40e5837a376411e85df171217bc25188b71816370c12c8dcd1a720394036817d032e0cac71089cb1c2d06f654c8a9f003601fc38787130536027450d8c4506e633e46128241055e24c445d86831a0232fc0df853b195a18d459d8307054e10942d683f316a60c7c76f858312ea303445e8a431c5630ec72a8eb91d4a094c4dc885b0c0e212433489150c7204940f2855d0c0210141c541758ada315418089a703da129c3dc82370dc1050e04281bf0a0a098437081d702da2ec41668c0b040212ec25985410506053455940e3805e2a7c00d8505153a0bfc16784a3122e2ffc049814301c6343a0a1ca9d05fe23ac3cf40e3984a090467c82af126222ec1538a99153e006c03f86831a0232fc0df829b0a7632b431a8b3b060e10946e283090b5a0fcc5a98dcd06321ae4606816d0bfe2a7425182cf05fe196461d8c45013a0dcc50d85bb00ba2454628884b0286001449f85a880bb3a9472a8e2b0c02371475c8633160a3b7c0b0402f80360b1c54c8a9f00fe06fc14d853b181a22f45218505047e343c00d82c700022a6454f807f053606fc606853b14861414363802f0d8e343c00d82c715320a6c0df8c0d0a76141402e858303ae1ba454c801b0a0a06fc14d853b153e3034163858303ae1bb42a6830d02be25d4521817515322a7c00d807f1dbe160c4ba8cf9184a0904157893111761a0c6808cbf037e0a6c29d8cad0c6a2cec18382a7084a16b41f98b53063e0b1c1868015181a22f45218e2b1876395475284a3122e11442ef816d0bde2b042ff826110e6376438786ed10b629545c486070d2a15340f68d39116e24543b8861508c2373c4168367098e388419580e3143905d60ba84c70c2a07b442d88331582129c228417599f2309412082af126222ec54c8a9f003601fc3418d01197e06fc14d853b195a18d459d8307054e10942d683f316a60c7c6e18dcd06321ae4389870f0d2a3b7c4ba82c7061a005c0088c0d148638ac61d8e551372094c43d8dd903b901763638d0f00360b1c54f830d15320a6c0df8c0d0a0a2a742518917012605d435486e9070e1adc2d483570d9500be01789750b06075c10a805d0d461bac2a682b90c2a07b431d885b037a08ba02eca99153e006c03f8505037e0a6c29d8c0d058e160c0eb870f0e261a5476f8cf9184a0904157893111761a0c6808cbf195a18d459d8307054e10942d683f316a60c7c18680170022005445e8a431c5630ec72a8eb91d4a37645c488b7040a370c6e681ef097e08f42f7882500ba211416d89a90c0e10ec7678915024901764c0837b0aaa120c164840505d20b5402e879c83df2a6403f897500360b1c54f830d002e004434185ad1caa33e465f8c25102a26e412981dc805f1b1c67c8c2504820abc49888bb15322a7c00d807f0d06340465f81bf053614ec656863516760c1c15384250b5a343c1f98b53063e0b1c1868c0d117a290c7158c3b1caa3ae42828ea5153a37140ba84a3122e3734354869d1686024c0b683190d72281461585ff122a1cf41958823088607bc13b89a51dbe3b3c0178a0d163607fa13bc5050126270c2aa8b23080a16bc365423f8ada3154361823f12ea160c4d381ed03ae08dc3dc423f953e0c345258a9c846f085443d423187c216aa117c84504a21cd210aca990b0625d445e8a43133e08440f686f50c76216c04780050c5a0654202851b08b62582108c6190c790816163830d0a0a128c48b84510126177c24c85ef090220544e0887305d211fc52a843504e614941fe8a4e83ff23cc05241ef9c56005c00882db135a10ec7678edf005d077616d860703da10ec48a861b16a2220469c882308c223cc4d541d798b609820baca9f061a2a7425185df153206fc14d853b003601fc60686c7122e05b42ff8cf9184a0904157893111761a0c6808cbf195a18d459d8307054e10942d683f316a60c7c6e28dcd06321ae41638017002222f45218e2b1876395475c8ea502ea0b6c429843b0656075c4d18edf1d9e05820ebcea500fe39543ba836700362a742518a9f061a177c2828cbf184a2a6402d8915163638847198edf0c1505d62288a43170214742b3855505d210142d7817480ff006c0eb807f1535075e55181cd114505d63ce85050a622c8c5d2415f847a1bbc3704145917a057a092cdcf06321ae40b08b1716a101fe54f801b0ff601fc06e812482132a644ba8583153e000416382db1486262c0a2852b1052203c26382b904a21924367885b136e17645d886e30522023c0844125953e))) (q (q (ReplayFast.packedGroup 6 0x340412082af117632fc01a8623028a3b7c3fd8d39195a048c5888635183e146452188bd139a16f45338a6105f2016c14887ef0382009c5aa82170bc2062a013c05d141a28440138073011e25cc43380090211016e03f8035197e2a7c00d8eb915321a0c00381451a7230941208cf9055e24c445d8b111a021fec65686350a32048c60f8dd9171222dc45e85bd10c20be430889cd14c2299c4c58a431dbe160c4ba81bf1caa14147528b9d136e07b40f3865f09fe023c316805b1b8637346f08e2b00ba283450880270592216c34b82b31202385c231877506ce1e240448235041e1e3c5828ad71c3e1d0c7198bf3119a24ba044c2010f2e05b42538bff04c101ce54c85bd10c2262c2c189750c22176431085e50d2e0aca02ece2b024a1e3a02dc239122d00d654c807f000e184454f801b0d0606fc72a8eb90a0a3a9467c8c251262340412082af11760a9c65f8a9d1b8a0bfc25784a30ece32b42ef863516760c1c01a82910fd22c943fa81c1070234e449c8519099a0f8452185971dbe126425d84b3156619dc04783990726176470b8e3f09fe38ac392403580362a7416784a30a0a024c54f82ff1532001c30881bf006a1e7c24c8257097612cc0e08269070224e431f83e1011e2c2201aca9900362a74257891702da2a7c17f807f09462ffc2ff8c25048233e4157893111760a9c6e287670d06340465f8cad0c6a2cec18383090a0a0b3c0498659000e18440df85ad006a126425d84b3117a262c68783f316a6373418c86b900b622f454e879f034e3b7c0b2850519f209ec14181f504b234e43c7805d08762834258895e80bb37143198b051c562a741678e551d723a9402e8161046227ca02dc1c104d20e0402d89390c7e0a4c1f0808f09fa2ab202dca9d094614140e082730ab624e201aca9900362a74257891702da2a7c17f84a317fe17fc16784510a0a024c2ef80070c22290c2ee8035008f0944142824e806b2a7416485e505d210d412e402f9d9a3b3c5aa89d513a2268c0394007953e30941208cf9055e24c445d802f00c62c440918d011532006c03f8683197e00cc4068cad0c6a146418f80df01ca37645c488b71dbe160c4ba80d501b238ac61d81bf1caa3ae42828ea51a1e1e3c6e7882d06561dd41b381970d8e069412b88eb006a1a4c0e0810b058e011c107814f0fde1fd402d8241055e24c445d8b110246340465f8cad0c6a146418f8b89116e1dd476f88bd037e16b472a8ea50946245c1c0849908a205b425d84b316ae10242308e211c6623342218175141a10ec347804d1312261c00388f90149016e6e1817d1c4238cc466844302ea21d4506843b0f1a089c15f85930cfa2a1201aca99153e03942c18975005e0354019880d01be06fc01a82f9061a23ac53983010522129c1fb8787033500d654c80e50b0625d401780d50066203406f8a43037e011c04480471d4a01fc72a8e2b153e30941208cf9055e24c445d802f00c62c440918d011532006c3418cbf0066203465686350a320c7c06f80e51bb22e2445b878f1b9e20b4195877506ce343c76f8c3b037e16b475c8505058e050c14887ef0fea0704085820f006a2a6454f801b00fe395401780df184a090467c82af126222ec0318b11006620346808683197e32b431a851902460c7c07288bd0f1e011c16381430fea1fbc7528e2b1bb22e2445b8dcf105a0cac3ba83671a1e3b7c2c18a43187616b428284a3122e177c228816d0bba016c20484611c4238cc305800905b6038c4c040359b86090c7108e33119a110c43a878d0362002415f8a850cfa10741938bf3006906c64668ea506ce3ae447389ab0c162d544f3826a8113287c4758c190d7a29cc1248c030d520a4410e808915b1065e752807f1caa2a7c612824119f20abc49888bb1622048c6808cbf101a32b431a8519063e2e2445b878f1b9e0cac3ba83671a1e3b7c0df8eb90036141454c8a7306020a4425384a30f0e18ec2f78dc3011e05f431682011c4208d4719820f042e23343c4844310ea3b5c3a48ed31d823ab450c8bf311aa164a0bacea5088621d41b388e7036205ec10b414f837e14140e08a990b063a943c386f50c76075c42d8217011e001409288990406283421d8051029e0304070821314b1050e76f8a990b0625d445e8a431c563ae42828ea503ae1e1c38780a1059204944228251050a260448287571312261c1118711094e276436c845113a2155a023cea500fe39547158a9f184a090467c82af126222ec01780631622048c6808a9900361a0c65f8033101a32b431a8519063e03946ec8b89116e1e3c6e7882d06561dd41b38d0f1dbe160c06a8c3b037e16b475c81710006227438984611c4238cc466844310ea06c40a188eb14e6300c02341438a0a0b1c00481d7057e0a444b440e5984a090467c82af126222ec54f802f00c62c440918d01003601fc3418cbf0066203465686350a320c7c6e28dcd06321ae454e84a3059e114417f86591c5630ec0df85ad1caa3ae42828ea51a1e1e3c3198b0506561dd41b3879f1dbe126412b84bb096607041c08b5712720f8c1f08e21156638cc33b88cd07320e4c2218e171c7e21d43c689ee81c72744039c4930aa900be14d802f0d861b1c2b6402f95322a7c00d807f01c6160c4ba829b037e303429d88bd148614140ba8cf9184a090415789311176) (ReplayFast.packedGroup 6 0xae410489e1108e0b4c4c081d7157228e2091ca9912ea048c36f41259536046c5508007153a2a6436988c106e20dcc09288eb1389049654c89750dbe190c3fd88eb18061fc42c181090a6a1a2401b41238fe2160c0848599006d0486072844282372a840038a9d15320db41878a9b12ea04841878aa106da2a7454c89751536001c3f3861b1146157c39b85130d8622f43f087f910061fec36885830b322d8c179810902be00dc4b289870aae28a43ec86170aea1bfc08d4121956a0aac06e86c70fe2160c08488a30abe13c441b8a51117a166401b811f0c32252410882b90412009e423882b05a620a4013411f95321fc42c18109006e1b1c0f6863b011e2dd44758001058e0b6c15c81d7147215d408786eb0de6147208dc4690591044e259849d0931042e274886e82132a642e0854681db1d145bb40e5969e2332071ce2b0ee902f65348720817709fc019869a814b287c29940a382362a8203fc5e5139e01fa045cea501421afc477407f93921792007c54b1779001e007800700fe068438c8a9f0322028a044c08b048a0edc05e407f953e01fc2db800e80ff029403f8aa3153a29b454f8a99000e068404440a5801e001c38c8a9f0342028a03fc007001e2a840528a9f153205dc03f81a3153a10ec3aa81df03420222052c00f000e2a7c0bb80a503461ef421d8754814b29b40d080a2801f001c0078a9f03420bb204ac283070101760d082ec803f37346f08eb91d4a007c02e4071910a15fa00fcb0506ce22144438b5b003d003e54e800f153e001c54c8070810b262c45e8bdc80e31c2404a82f9076216f2007ca9f001e1c24003400f800e2a7c0388a9f001e10140528aa3000e2a6454e897501c60644550808505f22ea405d851481c72a6454e8975001e101400388950e66037c1d889608177230426e4085953e0252038c2ff0129003e00780a5000e2a7c0c88aa1154613cc0e680950b0e02ec189837317762a6a007ca9f001e001c03f400f814a2a8c0e68007053e13cc54f8057001e01c404287b104ae05940514095897a1f0a007c0a515462a7454c858312ea0734003829f09e62a7c02b84bd03421ccc2708587091e12d462a8b0d0146125c05d8291001e05942538787012a1acc1e6811305a60da4227834711ca03b424282df05c6121a064c2f711f5029600380a5153e068417640a581922a7c0528a9d1536001c0c885291542023c13f8918819303240d080068193029454e80070192001c3848a9e81932a7c25e8a990fd2160c536861b12ea032445e82f9134e1ee43618494814b001c0d08a9b153e001c0ae80a3897a2254247830d143d022625e848f063a1f1a042c5eb13e204ba03fc2ff0f4d01ce40f87330c3901b64548a5a80d72a6c68785ad07e62d4a034ca9d09460bfc16583510665018605182ba80bb3ae4752836f0b4d016e02c8218804f216c0eb401f9d4a0dbc6e688231bc2110c3cc88751d5a1e3450c88c51c66103470f8869160a18c44428b58803704a409386190ca9001e54f800700360f0454e401b800e2a7c00d8a9b02f212dc00f830b006a0274301401f953e006c0038a99003e160c4ba802715362a643fd85b7028a05e40df861112ea160c25b829b117a01a44c5842d0d8e0be45d8805b173a079c10e8bab136e0a842b4864b0a59016e1488c0d10ce048408f8bf6804f141455188c3039a0dcc1b881bb11d6017200fca9f000e007c1e08a9c803f001c54f801b153605e40df8561153225d4034801f06160204475401f95322a7c003801b12ea2a6c2b081bf02f201a445e829b0a2e009c17c830d09161a4c52a8a1f10ce007c622809d04f60a0c0358a1b03e215040a68c04804f395400d8505000e2a6454f8583153625d42b081bf02f201a425b8bb10932128424e8073058e11cc44982d91a1e33e46128241055e24c445d8cbf1876082c680868316760c1c15384250b5a009c18f85b71b86373418c86b90ff632b476f80610536145c23a8dd9069e37841ad84410f2e026c5fa8391041e34e470b8b0500da1ebc0be805a80e70a6c28b8179037e14144758a1f010a0274606862d0f2e286c2f78235156605344764069917a0a6c25b8c3318aa15c4006801501aa190c53681d480c305e4398836506e6069c5fe405d8cf615c4180899905f2129c0b286bd0d66117c33f405b9d4a38ac3ba83671c4238cc3c988cd1c2e110c3a1898c800f006c54f800715461fb41b9837111d601a454d800700fe016c4c58a990c222a8c00d87ed06e20dcc47583b10a0a058c0e689750b7a0be41248a990b060a6c03088010c9e0172030c0610c9619343828c1480d32a7417f8a4a80c32a642c1856b00bb2e6413a405b800e2a8c00d87ed06e20dcc47581cd153e2a6c237805b000e2a8c0e68a9b08de01fc00d87ed06e20dcc4758505185e30ec3418e2b1caa2a7c67c8c251262340412082af1176343c1d2824119f20abc49888bb054e109460f8d011a2e37642d68ea5197e3b7c0308069060232b41f98dc3094212745a986e502a622dc6e68915105a22040a387751d9a3b3c1b3848313aa10a45c7882315ae110c710891e80b72a7417f82cf094624ac24d8b7f149e0d4c1f08358806b23ac349848e800f2a6c00340278d062cec5a98af91a1d001e54c807f000e184454f801b0d0606fc72a8eb90a0a3a9467c8c251262)) (q (ReplayFast.packedGroup 6 0xeea092ca991542173423284670db614240be8163024905f654c85cd0bca0b2425c87690b3905e670b8aee82c3110c2188789028a058420c414f829a053c47e4177909a054a076c0ed153104be715812e82eb154c183416190ea053443440858afa02120afc241036624c20acc38f023213420a9ced91759054676b874e829f3b5c459414d9dae2eb20a3cdcf0631051676f88c482873b7c3c841339dbe1d1a097c3210ee904b62cd877482532e543b8412786421dc2091c25b0ba1047e57e85d0823b1fec54f40bb837e02ea007c00f15450076012801c80d301a42dc406d80da2a8a087ca430a4d042652581a71521038e1b98c448117022c54c40d9834a292a052caa10b9a0e9c5548466811f2a643f88a2f115225f442f85a5011e2aa2042c58b0109023e00d8a99110613ba045c5770f9500ae38887150821007e2b680d915b5006e54d81bf15362a64015861b003e2a8c53680070e6e1f9c54e8a9f0d861f8440187fb011614a45b189c7024e006a045caa30e6e2a643f385830d8616642468545133a131c4ee86130b8228b451481d30c7625e42ab402b8056001a042c65d062a26d2015ca9f1536007c55188bd15322a744ba8d391b863094120811d0ff632b41aa87f10b061f544e381ed055a042431d8aa11c2e0a9c04785511dbe290c2cc80370036299c0458aa315322a743f8897503da160c084863b0b3200dc45e84b70056048c4b0840505360214362810f10be15d402c82c907ee126424b830d034a23ac50f812c810b2a8c2cc8a43117a131c15c89250a9e0b4c42d80850d5e1d7c29a86e7094e1b1c24b408b9d7201fc61d80a51caa376408f86c50aea217c34a86bf05921db41fb859b0602068465f86350ea2174458886e516f2038c715808a823f2a8c45e8a9912ea1fc42c181090b3200dc3ea8aa10c76023c52189c703da006c0528961080a131c15c89250002153c169885b023e03544758a57010a04a208fc29b15321fc40f6826d0d8e23ac42f809d0592056409940a5861e251c06e8acd0802175c0d3843d16ea23ac00082c705720b6c08788fb00b2027c3df407f953225d43f8858302120bcc31184c700fd0216284877b03ae14d436387c480372a8c2cc803714860bcc2c187f1117a25d40c7801b0c86259408f80a5010a1b14087840513121d7c42f857500b214d42ca840901ba0b242d0823d08d2078a015c58300561b22091ca990fe22a744ba8583021207b444f86230b7a14dc25386c8814b12dc2c189750c86256c24c802b80560fdc42d407f94862a644e380a50a9e211c03f8980823b2a6c00f8aa3117a2a6454e897501be184430c861505361fec3f88583024625444a2826d0d8e217c52182110b32082415c88a109ae211c04f88291436216c16482610cde04743bd81298ebe1aba091c01f1532186430a8aa3117a063a08fcaa3117a1a840c7896514521dec362883a80372a8c00d818e81db173452440a5953225d43f8858302122fe2015c30f111a12dc363897a804f28645db80ec803f2a7c54e8007004e029400f8b3d023e29b426e837106e600ac0db88eb0f89047e3ea8aa0814b009c00f8a6d153a001c4518aa10faa009c30d8a98809f2a841c18122804f001c54e8a99004e013c0cc87f3153d013e2c181430d1a2a7454c85830fe22a7c18084a70a69009e54f800715322a744ba81450b061fc408480a5003e299c5308a9b140e283450789ff02521b1c0d281a7025e13c421d88790b32009c0f6811f143e0c3416382db03ae013c4c089d310b5047e54c89750b061fc431d808f034a047c5ba869282532a6454e89750b061fc408489c50602129c29a8689006e04a2013c0370b06251430c82b9004e2492097ca9912ea2a84277812f0b9a20c438a871108220f9a094c3f7025105160cc87f3153d050e3638abc82531e1c094412f9532160c3f8878309e6075a094c8070591049612f824d0a5502960038a9d15322e443f88583153625d4084812509ba0dcc1b888eb138a07b454f8301094e029417380370a6a201c1fb8976824b2a6454e8975153634e46e18c2504822e44656824b055a0a9c2a880070fe2007c5508e150b9a22943ea8b371d4a3b7c06f89c512ae30ec40e86c71caa32fc42f86830c6a38ac57e8657068617443038b110f2a0c246e687af0b361dcc411836708861eac50c8e331c3e2a042678d0e82372a84289837f0269007e00f8a9e80e71cdc3f3860f0ac623d200fc007153a046c5d98a99153a046c4be80070b9a1fc43ea89010af2007c5178211144a1664097401f9a72370c61282410ff632b412582ad054e154454e811b000e2cdc61d8a990252229454d87f1120225f42e6857900e632fc31a87510ba22c441848125094e1f544e286c710be1a0c0d3829b01be130c76f8e550cae160c5488e1506861814715859b0c0e286c3b8879501360274349881b1bb2007a097c777154d04a654c8a9d000e046c3ea87f112fa17340948a2f0af225541088a2515aa2a9a094c7fb153a046c0038a9b156a1b1c54c87d50b9a1fc44be88a302a2138c45289010af2252456884db1666217c565882f106a147a092ca9d0b0606e436088de82472b7c36a411b800e2a7454c8aa102362a6c09284f1117a006c09180df0c3618544e288050d8e06940d3843b0fe2160c179855f146629441088599006e) (ReplayFast.packedGroup 6 0x13e20b8c6530a7104f61f884ad0ded046e4c285de821304f408d40d981b2042208dc03f06ae2b82082c5b1153500e60ca80390e6e05c455088b1145e2a740828a9b02362f0c0a7caa1145e22c42e5896b050e1b0c36887e50e4621b428f845d0d12171401b411b91621c3435d4039820a05c45508a9d032a2a6c0dd8a9f0fd622bc61d8075197e2e4465683290d062c542b787e50da21b0c452886110c618dc6ec896b1caa06d401c8075153a2e443418cbf195a0ca458a82c1020a05c45508195153e1fac61d8b7b023e22bc6ec861b184e20e40a7403983a6046c01c8167036d06ee5518a9b032a2a740b88aa112d6041403a8cbf114a24cc3838c2718762f24498815f115e0a1c6568683024620e454f8dd9029f370c03a8cbf0016057c65681230ece0c240b88e15153606547158aa10cae2f4c3418a9d0da225ac72a814f0436343a0a7caa10cae2a8c0ec8e15029e2a720cbc941107906562d88a9a824b160438988190249062e5bd817882e305c43fd8a9e82e305c40c58737032a041445e89dd145228b454e88dd133e26744ca868f0d861f94112877f04c1007614081bf09920074224419583162a740b88ab7020a22f401d868f153e2a6c20288a7010631840ec819505f20a045e2801d001221fa0cac10502e222f454e818b00762a6c04188c913062f1400482c70f41062e2d88a9a82e32a8c54d81d909ba0dc41b988eb0d3d058655182810fda07340c541218d9a068c0978120826b0a1c09a41258b022f32082ca9b020a049454e86d10b6104d636880c3053607642998c470d8e217a092c7fb153d04160ca88a515362a744b58e5503be00cc3e68b3d14ca29b43ee8a6b153e376455187fb03b2049409a8e151b8601d46568329182604143418cbf058230ec5bd811f0ece22bc6308e2b0cae3a9408d8167110e2a4c3b68bd310721b945bc88230376058208dce151b8632b419481050d060b045bd811f0ece38ac55181d90cae2a742d2811b166228d475c87fd1a1e20e40b88bd3032e086c6138af10b06199c3328556826b2a8c0ec846f07da1b4c1cb82e101060dc41c4851111d60c0434d849d04fa248455683fd082a168419e8337091d049655188a512d61dbc4c5835f0d12147c4288a51188604d2090c1210249077e2d88a9a829f065c0a78eb9110e046a0a7cdc30dca2de441184431d4a0d9c26f819715de3ae47198475029d06de43685b2832f370c54e87af09be3a941b388230886058443a8ecd1d9e1e344ea8483028a2e3c20c8aef032d053e50c88d111ee053a0cbc8691c66143c0a9419595362a840ca8a9b14da16c20cacaa30da60dc41b988eb0d3d064e2de8563006d062e4ae826e83130e3c65f8cad0d062dec51f417b888604961b38150814b38cc050407580ea315a050c75b03d9023e0ef88f71d7211d40f1408b954622c45e0404981162a8454c896f114a2a8c51781930b9a10fc104801b153e16dc75c82ff15360c446128931197e057c6568635023e002c41c84251a1e128c2cc87f10f06195c70a81e7011e02946e281891d4a01241848d3908ce028419882eb157a1ebc2c288bf065e16a421a8b130136177c65f8c2503de17f461d8059099e068c54b841f02a2110c5af8e5481172a6c54f8201154238ac14d801b05fe292c0d281a70b6e3ae42518bff17f613cc75282050116043c65f8c25195a18d4498815f0d06047c54c87f1114a195c70a800b1a1e20e451f8425024a05ec0bf885f157a058c2fe80a11b8a161461d83090b522f4c589821b0f5e208c0c58a2f15a230b40b0418b954225bc4ef889b08aa2e041e181b704750496715801b05fe292c0d281a70b6e3ae425181cd1542229454c896f0cae173470a8467031628bc51b8ad103ee05a423b8c1f1caa2f4c10580330c3602443488bb3024a16140cb85a90329082e4528dd91c562a644b786571a7209cc3a080df06de2824411819702c2262427f420180362a7c17f82051542080454d42058332222a0c4ca990fe22a8c4548a430b9a244c10287df047a062205dc1bf033202ec0ff41e184fe066420d81e083e33b3476780a1090606b20f6c42f03e106b600d82ff15320ba42e384350c7d066e4ba81ec82e30c24341883880930a6c00d8a9902e2059c0b98049035a066c06f8b451436000404e8c188413006c0cc820905fe2a7a104c01b149508163e9891284030a6c54c896f0fe217340b8816702e615f402481ad0336024406f89c50986286c36381a7013a17fc15b8689169107fe13f819914e507d6475827083e3107c0a8c87511a205420f7c1630335079e00d84a317fd07965368b5c83bb04b4719882306ce286421788f703b9022e54c896f0115078e3178151829a054446c41dd83c6077423a8eb883bf2c843c6814303be10320eec62f03b9078e590878d028610640efc6fb02a63a9442641dd8286053448d400b82be002a0eac2d100150706160800a82bf057c16041bd82b20b020bcc5530e820f5417a40e59046039432b8178836b26243554195880a0652024c171009206d20c4c3bb031208620ddc5611d7106e64148c16836f13142c841b385f610ec3d1408b8c32022a042c65d010a09720d8c5dd008e0b220d1c6cd1079066e54c861117a9065e0f48a7c8317062c550418f93aa112a0c5c46708ca10ca0bec4751d7221320b1c5fd1656)))) (q (q (ReplayFast.packedGroup 6 0x17742ff8c5f059227fc50885990b8e17ec0fc801f048d00be005801b05fe28343e080490fda0dcc1b888eb1495007e54c8b4512a2251442381b90459002e6128073154622f402e8cbf02be012400d801f115a12bc656863512621a0c08f800b1a722c442128a990fe2128c1da816d05fe126425d8ea509ea11440898211133e16dc75c8659012a03740258b571caa17fc0178c3b032637140f883311bb2307c097402f80e62a8c45e805d0092006c25188ad076a05b454c84af0fe217fc72a8c25197e057c656863512621a0c08f800b1a722c442128ea50422267c2db8eb90cb21e5418f8a9b1a1e133c017873b0caa01fa017cc2500e62a8c45e805d197e057c024801b115a12bc656863512621a0c08f800b1a722c44212831f09460ed40b68ea5153213d428280931486258c3508e17145a00ba03fcdd91b8a07c4097401f8036128c17f8bff00e6007c0e781ff0ec21d7454c85ff00e62a8c00f8a9b0536282c39c81cf117a017402485051532006c27a85b70946290c03f80df168a25444a28273108e08b40fb8981031e06e203fcaa3003e282c3ae8aa3117a017402485051532006c27a85b70946290c08d8451012606c40cd81ac803f037472a8aa314ce309403988bd00ba32fc0af893100922a6400d84f50b6e3ae42518d3905fe19641208ea5003e2a6c30880bb195a1fc4341807f0c6a047c6e2808503e204ac41c833106123764097401f80e60174024812101d606641d1801e81d730ec075412185362a6a075cc2500e62a8c45e805d197e057c656863512621a0c08f800b1a722c442128a4301d6132c3c0877906fa385c75280dd1caa012400d809514c2299c2828a9909ea16dc75c84a31c560bfc24c811302360ed4228809309762d5c0fb81eb0bba1e546158a9b063e2f4c6ec829b06ce0dbc139882301be110c12384ff02a103ae7528aa3117a0174024801b012a141454c84f509460bfc24c8113076a114404984bb16ae05b40fb81eb1a1e2a6c6128aa300e61fec65688bd00ba32fc69c86830f2a057c0918b110016109418f8a990fe2006c17f879f034a0844251804b0932037472a8a61009213d443384cf005e385c2e683bf01d60fac31f402f95321fc4551805d0bfe0844024801b0b6e3ae47158659028e2de4096802f0b0637140f88120805f2a643f885ff154622f47158a43157a1b9c6158711104600bc0bd40eb95321fc42e683bf01da0e3443840dd80e60174024801b07a603745be836b03562a6a039c13100360b3c2518aa30e6e2a643f38a4305fe00cc45e850514da22b4350899f133a12643c080930c262a6c039829b0a5218fc1a8833d067603aa098caa30e6e290c5cb8aa080bb017400d4129829a05f40a9405b92fe3b3c3008aff1342016a093cdd906dd049609488b9024d041625d8416819f32fc08240ab80761aea02dc17302ce04ec55885a10546016a045c325015610ea041ca6b036901e6590814d109a04cc76983a1083101d60d3803080bf2bd40d18add15dd013636b8aa2807300e43fd8a9e80732a6c03c81d900be00e406886c301062a7c187829d01162a8409e8a9d0da211bc0898401053622944b5804d06f20ddc475840b0a7e0a2409289210b4a1c7428482d3106220bc62e8ad311c604c4067809f00b211dc1ce815b10b1013601c80d1153e0c3c09e8a9d01162a84200896b00f2017c54d88a50536044c04181d908de01d4368829d0fca1b0c51184db009a2b441ee813f0b96169409b81250a3e238c09884a70d12027c04e805905520e740ad8808827b00e454f830f00f2292c0d381a5102103c640083ff02c603c2045c03901062b3c54d408380be1b0c03c80390e6e00ec54f830f011600e454f830f00f2020c3cf408b953a1b440458aa1145e1ac4521896b0e4604944eb8a6d149a15d43dd84c7166a0d8209bc6c310021c9a045c03907ae1a02041c039034e069423b81d1007101e602f8aa30e6e0a6454d8a9f00720c3c5508be700f20dac475869e809b2a8c14e830f03b20344271804d09da044c1e88aac80bf16c454d404f887a2f9a01cc039153e013c0b8818d026a1cdc0db8a2f14da22c438687bb05462a6c04581d905fe00cc251813d0c560c0425984bb034a017c04181b3087601340ca405f80be05c402781b7145e29b439b88b10e1a022c54d814f0d75017e088813711d6027450d84491242143402f41b7953600e4251804f02e229b439b8a9f15420b3c45e850705fe024c22a886507d2063463082bb01f623820cac4b309760d0419f868a825f1b9426f8e2b0fee0394097817a82e316c454d413789460bfc1628137067215ca09bc009058a0af2027c039009e2a7c17f80d9153504d602a846a820b32b435a404f820a1f943618a9b15462a840ec88a508de00e4251813d00662a7c17f87fb060218ac1318259096612ec0b888010fa61fe43e8880312420d2c50d89eb013a23ac1628573026a25ac09b868f0ade261c02782b50aad05c65508a9b020a2a7c01c8aa303b204f423788a50946046c17f862b060212ec259826300ea1b0c019892102e2059c0b983ff0e26086450d870b0b12027c04e86a3073a31220b8c0750d860eec1318465032a262c42885a314a217dc0b8419584c600e417f80750d86128c0198a1b13d6027c04e839d09aa23ac2028001058a04c42b9805902b6) (q (ReplayFast.packedGroup 6 0x3a9465f86c3115229b435880370b6e00d44b68eb9014a017c2f98c270b06025c0df8039050214245138bd9044a0b2c0eb409781be15d4051400d953600240038a9f0cf20f6c06a84210106128c361803918c606fc03c88a914da0a0461e89dd03a61a645ec8a271456126408980e1086a0b2c25d8335089a011400681a91442124c2ea40959b8a044426f8bd911322bbc28488d31c66126416980b70141024e0c88a9e8117385400380390b5a22a467c86830e261c3c31180a31876309c457821b09be065a03cca6d001222c454f8a130fae18a43138bbc8053072c2518039056e05941e2802901ea0aea01ac03305d60eec387869d097e092422c8437034a098c02c80b9006a034c04b402b8b1a2a1c09b401195360024008861f0fbe1f5c5de401191522004361819107fe040c4c581910d86058c17580070072318c4548a43037e278c04980f900220384124819900f222a452180090d86058c049859f1456289c400870f08b2279434e80bd0056242446b87e3038e1a1c10f87010c8e135c04a40798a5e291c2a5899680ef38ac32b8aec80eb02bc5cd403b880a10044af400980122a6a00dc057013e026c21a89670191004645e8a6d156e262c1408a9d12be06743068068801b001c07780e902822acc33b4009800e1a0c2d68085020a003461d81cd05362a7c0f085b1033e22bc0098cf902320abc65688bb054e00f42128009154202ac01d8cbf18c20a0432b8e151caa3ae475284f302ae083c7158dd9183e2f4c1b38011080a229c57f8a830f120dbc411844300363a9432b8e5512b21fa403a84f31b8a370c4fb8873059617bc0c0407589be2bbc7198a1900f1006e6138079143238cc02f85f31a1d0046042810509e6055c00685b1007629b46308009154222a4008868f033a01a2009ccad030633e465f8b7b0aa62d4c0678d0e80132a7c00680e309ee04140e68013080a001c1408bc5114e2474004830d057e2a0a009c8bd0022038c003807501622f12008c085153a006c2d88a6d00761a3a006c007022a0a0406185f9001a2a840088a4311522b4c5a386c3026e2fec0b1401180220bfc54f40119152022c14081cd04de1b1c1ff810317f6058a006c115117a262c00680110161003614081cd010a04145b980c3001a021400981a501b1003603b800d034e036203bc4f7039a0adc21d80770426139206cc0ed01b102c61f4808d09ee005c00480b1060a1e941618849075624444824115810a2a7455b85b0815702ac55083f506e600245e2811481db00cc55b878501da2a7208ac0ab15420fd41b98a9f0012006c17f84b7181d041601c800a817b290c4f380bc81c32a741ed806881572a7c25b80ab05f2048405589270942127400380c3010a2a6c2d8829b0a2604140708ab700122f1404e8114824330fc54e411584562b9a055c007015616c454d40ab810a04540558a9c823711945eb411587822a7a085c03918c611c2081c98b111103b654f82ff04c6292a075c7e90cb503562d887d701a9037e55184c714b503762a58aa281b30a040fa40d581aa02145218aa281ab03542d88a9a81ab255c4a780850d4e2a8c3138629098d02967158657014900ae485802b0eb20e0a05fcaa11c2a195c41040bb953e1fea010c67903b60bf200cc0190042008c54140b3894a05ac07a867280f7119403d82c881632a8421d877c815b19dc0fe8509039e1a82053c8bd154502563cd82b88127131c4d78a7a81170a8c40084fa810b001c54d80850116074454f4085953a022c01c81c30b6213cc0e6828109c62f140cf803b062e012454f8609010a29b44b58bd908f619e2045c37706f223ac045409195422cbc107890f03e61b6c2848bec805300a40b483c481171a7c54d408585f20ddc3048001007213cc0e6894b128625544a980d1050202145218ad3026e05fc43180830d86152c35885cf03a627941c18a47056200da042c401171602fc290805117b22a6a03fcaa311961d3435340738306202c2a18b531a720a5c53689f5184d01be01c800a80bb2a746e2865902061db2026c183197e1a0c0c5404b855e22ea024caa1058e134a023c1c912e5010667c8683060d00f667c8119055e0e3c45d8cbf195a1a0c5bd8174805f13cc5b44029816202ca003c00b000d007e046828f0a06080a005ca9f00822a6400f80df00162254024801b05fe00bc5258599034e06945a2843b00022a6c6228c18803f006c014800b09ee2a6400f87f101da16145f587d50b9a006c17f885d0c7e248c0fd8395007a2a6c0a48a0280530994024401f8082002c55084f7039a007c00d82ff10ba128c167862b0b6e044c04a8bfb021e292c0b281f702d207ec41383b10976069c21d80ad014e04541f089b1155a10144c5829504e6035450f81b305b60d045c0806f00520ea439a814b165101060258a990c361f9c00f800b00360bfc02385cd12de02445f583bf0872161454d8033068a0a6c27b842b008218fc01e892280972a840c88048808f002c00d82ff1536076401980e3053613dc0828c430762036448b8bf10946292c61f82cf022602540c681fb02ca069c475808b0f6e0b6c603810b067e0d0407983e100de2bec5a0401f803e1fea017c01b14962574026401f805e002c54c87f100360bfc13284a314960f0408780490762209c5ff811b034e06942da82cf008e) (ReplayFast.packedGroup 6 0x2600480070b622a6a004ca9f00520bfc61f8a9f097612cc25f8007010a041405c84f3153602c42d68cf900122a840c88cbf05a20434687802f1d72075434180290946031c6ec88a50cae38ac70a8ea51caa043c1808091006a00ac0aa8c3b008e32b401e8189019e25ac5bd8425183e2d4c5e9836f06ce02ac22180b310ea01dc47f805f00721e3c48a814d00c6309c57f821700d61fa430d85830b9207a43224047810a041467c800915422a7c0c88c3b071e202c01481190096195c7158e151bb201745e98dc5005e3ae432c8e55173e1b945bc80ab0886027c5a987fb019d00be54f85b7005100ae0038105109e00bc3da4029953600a42d88006805300ac6138241010a041467c82af054e00a46e180091c2a2a8405c80071d4a395432b8a9f1bb2064426f8cbf12621a0c45d8767008e154c18383090f5e02940558367088602cc03b8aef110a22440288a9a808f18d45c88cac80572a740048aa1020a13cc2c187e9114a2a7c0c881cd005629443fd8047007a30ec5d1898b13c6022a023c085020a33e40048aa1153e064465f81d51b860b4445d87670052376426f86571c2a02e40038ea51caa0c243d780a501560d9c22180b300ee2bbc448888500a22a6a014ca9d008e00a4613804d172202140048aa117461fa42c184f309ce263c17c81cd00562944045c6c3114a04dc3b18034809b02140238029184e0024550810519f234e434184e717221ccc6568cbf06522c5404d402980122a840828cf915362e44656804d153e0644014404d849604140e2800719f234e434181790c6a06bc65f40479876001c0238a9f020a002455081910d060e3c65f8cf90ff632b45bd8553012d011e0828cf91a7216fc0cf804c806b229436180f08013001c04684f3011e0734004802b017200cc0238035034e09e41068a9a8013001c046804709e6022c0048371019902e61408006816f2a74251811081673a9447b88ff025200e2058c1c5003102ae32b8b60814b1ebc45f40a382d60a3454689368143023416788651131027e26f8aef1c6628641f78b210f1a3a940bb8038813b385c715812c81372a6c68784a8812f2a6c687868315f216b45a940478502011a024c36b009101ae202898b12fd01460e2876a805332b41948c130d0632fc31a855300d5008601080290d4100e601c80510285025618782f912b501ce0398aa2801300240b0409389e630f4551407f8dfa01fa023c00b008d0036006872c8123071400484ea811f002c518408b839a00242c3405f80be2a7a03cc00b18c50136656804c807301e420c400b8072002a03dc039001501e637d800910d1000e0018aa280db0794551405180120512027c651154501060ce8aa2806f2adc551403580121f6a016c0c1154500ae00484e0805328f45514021944e2a8a008ca2b154500364cf8aa2800722a40018a9f03222b4c36188010022290c015400380062a744b58a9b115229b4004800714862a7c0068679114e316421c8b8d045100360048007007233e461d8119055e024c45d82a70006370c3b38a9d1536318c0df800d0a121a64397820f153e3764752829b0b5a01e4140868315fe2f64059803d002600845fa804707da19dc00e8eb9025e39543d481a7009d00860048003153a37646e18a9b0b5a30ec00388af00721a0c0498079153e003428481bf05022f64059801309be00f46568c6315fe33e408c82af11760a9c3b386990e5e083c7158ea50cae32fc3618a6d1c2a2f4c1b7882315de107c71980a5085e3ae404784b7021602fc24c80cb15ae129c227816d01d6309c48a8d0e803b2a7c25b851705ae0d741a7400d953600240018a9d153e38ac6ec8ea50cae001c01c8cf9187604641578093071e22ec1538dc30ece25ac65f86c318c616b40df8079115229b4140868300da2774687899d133e1d343e487d718b2202c2a58021087202ec38d8b9f05ba15ec0ad8aff009e32b40098c1f0dca016470a84df024a0dbc3df809d178a2fdc75c80a515de022c6f7809110ee1b82001c009000e00e467c8c3b02320abc049838f117632fc4578a9b18c616b403c803305021a0c2518a9f1bb2196471586571d4a000c4b8896b12de3714088805d184e03fc00e8bc915fe38542a9804117a61b942db8d0f16f23ae44c885f10149000e0048a9b153e290c0038135094600e46318079115200cc536800d00061ac462c8c3d13ba08a4513899d133e177c4ca802d12b610e44af81d305ca035c435887312fe0894249802905de0b1443e400395362a7c52184a30d860a6c003803918c606fc03c88a9006629b41408111006a142434c8bd900d2112421a8003114e014408483e90ae6101421c80f30e2e0b4c3e8884505ee0ef403d4035801a2a6c54f8a430946024c36181bf00f222a40198a6d0012001c03689dd133a1f5c3e785df0a96256c21c83bb030a061c4bf87030e26150452e89b3023500360048a9b153e3a9432b8e2b0cb2001c09a8dd9094600e467c8c3b02320abc04988bb054e318c2d681bf00f222a4140868301761c6c33c8bd1007a004c57f8e15084a307c5e9836f012a003468787cf0e961f243a68093187600240038039017600f454d85ad115e1a0c0098dd9153e04d403c82810e362f4470a836f1c56195c67c8119055e22ec1538425183e2f4c631867915fe32b40e8840101aa))) (q (q (ReplayFast.packedGroup 5 0x12cc02a85e302dd003e003803505021894005800f154214140468037009a262c54e82f90082128c167838506b2238407b807504ce1242007c00715420f5c007800705022a841eb8505011a0b3c1668a9d0022005a007c8e10f42005400383c707920a0400583d708421414046820312e602bc03e843d034e123c54f8069097612cc0078017020202d446740178016003c07e8101002a02bc0304015837e2a6a008c0d1000d003e4c580390c4600d42118861009d00160038a9b0502068406187b28003008c2518005000e16c4006801f0002265454f802309460bfc038803d001e01e4003400f886a1d940038a9f05fe01a4016815b00b22d02002c451000e06fc0148ae502da006c2d8800d003e00044ca8017002a2a7c01180250016020c01c84a30d860bfc038804b03a60a0400c8069086a00b419a82d5008a00fc25f81a915062d0400280fb00b223840ad85fd004200440078aaf01ae122443986dc8053128c01180710052073c049844c8053001c2d88a9f0046002c25182ff000600ba00fc007153e008c00585b10946007c17f85e300520594001802e8053001c54f801f0bc6002c15b82e50386019c0188007153e16c400f80290006045a014c0070b62000c5728028806300c400380030b6100c6550828100c900be0038aa1011a1414432802f069100a60038023153e006c17f84a3154221944098e17197e009465683290d062c540e082c1001633e445d85ad0b62343c4058b9f084a307c72a800d007238ac03888af1bb23a9401980b7176a111c61d8c27005201ac48a80308067001c00580330b6100c602f806c804b001c17f80710956010c19a84350016001c04382070146073c0494023800e0b3c2d880031541007e00381a70061006e00d8007153e01fc2d8401b800e01cc0238a9f00ae014c2d88191154223840ae8023087a06fc00382ff094621942a084bd0b620a9402b806f00e2028455d801f0516006c22482bb011219b41d78025176a01da012c0070e52088407380248067001c1408033037e0064083407f859e026203bc02d1325009620181388037002400d4023953e0bfc012802301b61522039ca9f00e606443d0800680e716c40034071800e00d42d8400980121302010c0090041000e004800280db00240ee406b801201ca031c00900fd017600480ac80a30024097404f801201b2007c009001d0136004804e801b0024006404180120102025c00913b900de0048036805b002401640478012231a01ec00901b900e600480a680230024008403580121bf2017c02f073d00ae715802a805f02a422b402b81ca01c44114029997e32b401e83fb06dd) (ReplayFast.packedGroup 3 0x229c02d8677041e0aec028801d1d71005e54e8001800e0fa40004015800e2a840408049178900460038005197e003c61d8159038206f4341811d195a2dec08f8839084a343c4578e17184e086c18f807b024e0274003800f115e0014341811d195a309c61d8cbf122a005472a829b00210056003800f1876001465f88af023a32b4341821b1d4a0d9c7158e171542376457a805f005638cc2218015077228640594015800e3764107801707d2005200bc20f1bb2000400acdc315ae009c0594011800e003c5508505011a10841eb80c5153e19e4187840115620aec16688e10f420eb41d980db01ee0dac1a783470976)) (q (ReplayFast.packedGroup 2 0xe45508505011a00d4000816904660024005862d04aa0172000caa1002e001c0028cbf001e30ec0ac811d195a2dec34181bd023e20e400885ad0016004c0e08425063e3a94550808d0002370c00a8007153e186c01a803912ea025401d8dd9001a0024002800b0d8639544fa80630502030c1f681bf00f2) (ReplayFast.packedGroup 0 0xa9b000e16c40018a9b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x490088040000040a0000000000004000824004000000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x490088040000040a0000000000004000824004000000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x490088040000040a0000000000004000824004000000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 86, 98, 101, 107, 122, 173, 175, 182, 206, 215, 219, 228, 231, 234] 0x490088040000040a0000000000004000824004000000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
